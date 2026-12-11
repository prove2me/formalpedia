-- Prove2me | Theorems.hex_b1.hex_f1.Thm_IlanSharonWolfson2026_thm511ii
-- name    : IlanSharonWolfson2026.thm511ii
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:50:16.039451+00:00
-- url     : https://prove2.me/theorems/b1f10f85-b63b-50f0-bbcd-32de8e74b118
-- title:
--   Theorem 5.1.1(ii): leakage at the onset $t=d_0$
-- statement:
--   Let $K\ge1$ and $g\ge1$, and let $\sigma_t(\varphi)$ be the eavesdropper's state for $t$ copies of the $g$-qubit GHZ carrier of phase $\varphi$ under the uniform cyclic key ($K$ labels, angles $2\pi a/K$); $d_0=K/\gcd(K,g)$. For all $\varphi,\theta$, $\sigma_{d_0}(\varphi)-\sigma_{d_0}(\theta)$ is Hermitian and $\Delta(\sigma_{d_0}(\varphi),\sigma_{d_0}(\theta))=\frac{2}{2^{d_0}}\,|\sin(d_0(\varphi-\theta)/2)|$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.1(ii)

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem thm511ii {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) (φ θ : ℝ) :
    ∃ h : (sigma K (d0 K g) g φ - sigma K (d0 K g) g θ).IsHermitian,
      traceDist _ _ h = 2 / 2 ^ d0 K g * |Real.sin (d0 K g * (φ - θ) / 2)| := by sorry

end IlanSharonWolfson2026
