import json
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "DejaVu Serif"],
    "font.size": 8.5,
    "axes.titlesize": 9.1,
    "axes.labelsize": 8.4,
    "xtick.labelsize": 7.6,
    "ytick.labelsize": 7.6,
    "legend.fontsize": 7.2,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(BASE, "experiments", "benchmark_results.json"), "r", encoding="utf-8") as f:
    data = json.load(f)

fig_dir = os.path.join(BASE, "paper", "figures")
os.makedirs(fig_dir, exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(10.7, 3.05), dpi=300)
fig.subplots_adjust(left=0.06, right=0.99, top=0.84, bottom=0.22, wspace=0.31)

T = float(data["trials"])

# --- Panel (a): 5-Vector Falsification vs. Repair (1,000 Randomized Trials) ---
ax = axes[0]
labels_a = [
    "0-Sig PK\nKey Break",
    "Honest\nVerify Fail",
    "NT 2*Adv\n(Sign/Sim)",
    "PSI 2*Adv\n(Signer ID)",
    "Split-Key\nND Deleg.",
]
orig_rates = [
    100.0 * data["lasdvs"]["pk_scalar_0sig_recovery"] / T,
    100.0 * (T - data["lasdvs"]["verbatim_honest_verify_ok"]) / T,
    100.0 * 2.0 * data["lasdvs"]["patched_nt_adv"],
    100.0 * 2.0 * data["lasdvs"]["patched_psi_adv"],
    100.0 * data["lasdvs"]["split_trapdoor_delegation_ok"] / T,
]
sf_rates = [
    100.0 * data["sf_lasdvs"]["pk_0sig_recovery"] / T,
    100.0 * (T - data["sf_lasdvs"]["honest_sign_verify_ok"]) / T,
    100.0 * 2.0 * data["sf_lasdvs"]["nt_adv"],
    100.0 * 2.0 * data["sf_lasdvs"]["psi_adv"],
    100.0 * data["sf_lasdvs"]["partial_key_delegation_accepted"] / T,
]
x_a = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x_a - w / 2, orig_rates, width=w, color="#C0392B", edgecolor="#7B241C", linewidth=0.7,
            label="LaSDVS / LaSDVS* (arXiv:2504.16571v2)")
b2 = ax.bar(x_a + w / 2, sf_rates, width=w, color="#1F618D", edgecolor="#154360", linewidth=0.7,
            label="Repaired SF-LaSDVS (Ours)")
for rect, val in zip(b1, orig_rates):
    ax.text(rect.get_x() + rect.get_width() / 2, val + 2.5, f"{val:.0f}%",
            ha="center", va="bottom", fontsize=6.9, color="#922B21", fontweight="bold")
for rect, val in zip(b2, sf_rates):
    lbl = f"{val:.1f}%" if val > 0.0 else "0%"
    dx = 0.045 if val > 0.0 else 0.02
    ax.text(rect.get_x() + rect.get_width() / 2 + dx, val + 2.5, lbl,
            ha="center", va="bottom", fontsize=6.7, color="#154360", fontweight="bold")
ax.set_ylim(0, 138)
ax.set_xticks(x_a)
ax.set_xticklabels(labels_a, fontsize=7.0)
ax.set_ylabel("Break / Failure / 2*Adv (%)")
ax.set_title("(a) 5-Theorem Break vs. Repair (1,000 Trials)")
ax.grid(axis="y", linestyle="--", alpha=0.35)
ax.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.7)

# --- Panel (b): Secret Key, Public Key, and Wire Signature Sizes (Bytes, Log Scale) ---
ax = axes[1]
labels_b = ["|sk_V|\n(Verifier SK)", "|pk_V|\n(Verifier PK)", "|sig|\n(Signature)"]
lasdvs_b = [
    data["lasdvs"]["skV_bytes"],   # 176,640 B (two R_{b0}, R_{b1} trapdoors)
    56 * 256 * 23 // 8,            # 41,216 B exact bit-packed (b0, b1 in R_q^28 per line 673)
    data["lasdvs"]["sig_bytes"],   # 43,776 B
]
sf_b = [
    data["sf_lasdvs"]["skV_seed_bytes"],  # 32 B seed
    9 * 256 * 23 // 8,                    # 6,624 B exact bit-packed (t_V in R_q^4, p_V in R_q^5)
    data["sf_lasdvs"]["sig_bytes"],       # 14,848 B
]
x_b = np.arange(len(labels_b))
b1b = ax.bar(x_b - w / 2, lasdvs_b, width=w, color="#D35400", edgecolor="#873600", linewidth=0.7,
             label="LaSDVS (Dual Trapdoors)")
b2b = ax.bar(x_b + w / 2, sf_b, width=w, color="#148F77", edgecolor="#0E6251", linewidth=0.7,
             label="SF-LaSDVS (Trapdoor-Free)")
for rect, val in zip(b1b, lasdvs_b):
    lbl = f"{val/1024:.1f} KiB"
    ax.text(rect.get_x() + rect.get_width() / 2, val * 1.22, lbl,
            ha="center", va="bottom", fontsize=6.7, color="#873600", fontweight="bold")
for rect, val in zip(b2b, sf_b):
    lbl = f"{val} B" if val < 1000 else f"{val/1024:.1f} KiB"
    dx = 0.055 if val >= 1000 else 0.0
    ax.text(rect.get_x() + rect.get_width() / 2 + dx, val * 1.24, lbl,
            ha="center", va="bottom", fontsize=6.7, color="#0E6251", fontweight="bold")
ax.set_yscale("log")
ax.set_ylim(12, 1200000)
ax.set_xticks(x_b)
ax.set_xticklabels(labels_b, fontsize=7.2)
ax.set_ylabel("Size in Bytes (log scale)")
ax.set_title("(b) Key & Wire Footprint (-66.1% |sig|)")
ax.grid(axis="y", which="both", linestyle="--", alpha=0.35)
ax.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=6.8)

# --- Panel (c): Wall-Clock Execution Latency ---
ax = axes[2]
cats_c = [
    "LaSDVS\n0-Sig Break",
    "SF-LaSDVS\nVerify",
    "SF-LaSDVS\nSign",
    "SF-LaSDVS\nSimul",
]
times_c = [
    data["lasdvs"]["pk_linear_solve_ms"],
    data["sf_lasdvs"]["verify_ms"],
    data["sf_lasdvs"]["sign_ms"],
    data["sf_lasdvs"]["simul_ms"],
]
colors_c = ["#C0392B", "#148F77", "#1F618D", "#2874A6"]
x_c = np.arange(len(cats_c))
bars_c = ax.bar(x_c, times_c, width=0.50, color=colors_c, edgecolor="#1B2631", linewidth=0.7)
for rect, val in zip(bars_c, times_c):
    lbl = f"{val:.3f} ms"
    ax.text(rect.get_x() + rect.get_width() / 2, val * 1.18, lbl,
            ha="center", va="bottom", fontsize=6.9, fontweight="bold", color="#1B2631")
ax.set_yscale("log")
ax.set_ylim(0.008, 4.5)
ax.set_xticks(x_c)
ax.set_xticklabels(cats_c, fontsize=7.1)
ax.set_ylabel("Wall-Clock Time (ms, log)")
ax.set_title("(c) 25.8 us Key Break & 0.49 ms Verify")
ax.grid(axis="y", which="both", linestyle="--", alpha=0.35)

pdf_path = os.path.join(fig_dir, "fig_sf_lasdvs_eval.pdf")
png_path = os.path.join(fig_dir, "fig_sf_lasdvs_eval.png")
fig.savefig(pdf_path)
fig.savefig(png_path, dpi=300)
print("SAVED_FIGURES_OK:", pdf_path, png_path)
