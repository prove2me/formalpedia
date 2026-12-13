-- Prove2me | Theorems.hex_57.hex_8f.Thm_IlanSharonWolfson2026_lemma402
-- name    : IlanSharonWolfson2026.lemma402
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:51:42.682245+00:00
-- url     : https://prove2.me/theorems/578fb0cf-e7c3-54e7-a941-75bc2eff2309
-- title:
--   Lemma 4.0.2: an extra copy never decreases the trace distance
-- statement:
--   Let $K\ge1$ and $g\ge1$, and let $\sigma_t(\varphi)$ be the eavesdropper's state for $t$ copies of the $g$-qubit GHZ carrier of phase $\varphi$ under the uniform cyclic key ($K$ labels, angles $2\pi a/K$); $d_0=K/\gcd(K,g)$. For all $\varphi,\theta$ and $t$, both differences $\sigma_t(\varphi)-\sigma_t(\theta)$ and $\sigma_{t+1}(\varphi)-\sigma_{t+1}(\theta)$ are Hermitian and $\Delta(\sigma_t(\varphi),\sigma_t(\theta))\le\Delta(\sigma_{t+1}(\varphi),\sigma_{t+1}(\theta))$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Lemma 4.0.2

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem lemma402 {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (φ θ : ℝ) (t : ℕ) :
    ∃ h₁ : (sigma K t g φ - sigma K t g θ).IsHermitian,
      ∃ h₂ : (sigma K (t + 1) g φ - sigma K (t + 1) g θ).IsHermitian,
        traceDist _ _ h₁ ≤ traceDist _ _ h₂ := by sorry

end IlanSharonWolfson2026
