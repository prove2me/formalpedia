-- Prove2me | Theorems.hex_da.hex_6b.Thm_IlanSharonWolfson2026_thm514iii_weight
-- name    : IlanSharonWolfson2026.thm514iii_weight
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:52:30.509532+00:00
-- url     : https://prove2.me/theorems/da6bf753-55b6-524e-a380-3f8427230f81
-- title:
--   Theorem 5.1.4(iii): every factor value carries weight at most $1/(t+1)$
-- statement:
--   Let a phase key have $M$ labels with real weights $p_k$ and angles $\alpha_k$, carriers of $g\ge1$ qubits, factors $z_k=e^{ig\alpha_k}$ and moments $\hat\mu(q)=\sum_kp_kz_k^q$; the key hides $t$ copies when $\sigma_t(\varphi)$ does not depend on $\varphi$. If $p_k\ge0$, $\sum_kp_k=1$ and the key hides $t$ copies, then for every label $k_0$, $\sum_{k:\,z_k=z_{k_0}}p_k\le\frac1{t+1}$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.4(iii), first sentence

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem thm514iii_weight {M : ℕ} (p α : Fin M → ℝ) {t g : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (h : Hides p α t g) (k0 : Fin M) :
    ∑ k ∈ Finset.univ.filter (fun k => Complex.exp (g * α k * Complex.I) = Complex.exp (g * α k0 * Complex.I)), p k ≤
      1 / (t + 1) := by sorry

end IlanSharonWolfson2026
