-- Prove2me | Theorems.hex_af.hex_12.Thm_IlanSharonWolfson2026_thm514ii
-- name    : IlanSharonWolfson2026.thm514ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:52:08.348917+00:00
-- url     : https://prove2.me/theorems/af12fc37-3f92-5c81-aa55-8a3a62277e25
-- title:
--   Theorem 5.1.4(ii): hiding below $t_0$ and leakage $2^{1-t_0}|\hat\mu(t_0)||\sin(t_0\delta/2)|$ at $t_0$
-- statement:
--   Let a phase key have $M$ labels with real weights $p_k$ and angles $\alpha_k$, carriers of $g\ge1$ qubits, factors $z_k=e^{ig\alpha_k}$ and moments $\hat\mu(q)=\sum_kp_kz_k^q$; the key hides $t$ copies when $\sigma_t(\varphi)$ does not depend on $\varphi$. Assume $p_k\ge0$, $\sum_kp_k=1$, and let $t_0\ge1$ with $\hat\mu(q)=0$ for $1\le q<t_0$ and $\hat\mu(t_0)\ne0$. Then the key hides every $t<t_0$, and for all $\varphi,\theta$ the difference $\sigma_{t_0}(\varphi)-\sigma_{t_0}(\theta)$ is Hermitian with trace distance $\frac2{2^{t_0}}|\hat\mu(t_0)|\,|\sin(t_0(\varphi-\theta)/2)|$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.4(ii)

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem thm514ii {M : ℕ} (p α : Fin M → ℝ) {g t₀ : ℕ} (hg : 1 ≤ g)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) (ht₀ : 1 ≤ t₀)
    (hzero : ∀ q : ℕ, 1 ≤ q → q < t₀ → moment p α g q = 0) (hne : moment p α g t₀ ≠ 0) :
    (∀ t : ℕ, t < t₀ → Hides p α t g) ∧
      ∀ φ θ : ℝ, ∃ h : (sigmaKey p α t₀ g φ - sigmaKey p α t₀ g θ).IsHermitian,
        traceDist _ _ h = 2 / 2 ^ t₀ * ‖moment p α g t₀‖ * |Real.sin (t₀ * (φ - θ) / 2)| := by sorry

end IlanSharonWolfson2026
