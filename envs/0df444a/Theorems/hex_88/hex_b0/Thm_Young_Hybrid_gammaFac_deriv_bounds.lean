-- Prove2me | Theorems.hex_88.hex_b0.Thm_Young_Hybrid_gammaFac_deriv_bounds
-- name    : Young.Hybrid.gammaFac_deriv_bounds
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:49.754008+00:00
-- url     : https://prove2.me/theorems/88b02e53-05de-5550-8937-061a7523c61d
-- title:
--   Derivative bounds for the gamma factor
-- statement:
--   **Derivative bounds for the gamma factor** (Young (4.8), with polynomial dependence on $y$): for $0 < \sigma _0 \le  \sigma  \le  1/2$ and all real $y$, $r$, with $s = \sigma  + iy$, $|\gamma _s(r)|$, $|\gamma _s'(r)|(1 + |r|)$ and $|\gamma _s''(r)|(1 + |r|)^2$ are $\le  C (1 + |y|)^5 (1 + |r|)^{2\sigma -1}$. Here $\gamma _s' = \gamma _s L$ and $\gamma _s'' = \gamma _s (L^2 + L')$ ($hasDerivAt_gammaFac$, $hasDerivAt_gammaFac_mul_gfL$).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaDeriv`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean#L391-L440

import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.gammaFac_deriv_bounds {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, σ₀ ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (σ + y * Complex.I) r‖ ≤ C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) ∧
      ‖gammaFac (σ + y * Complex.I) r * gfL (σ + y * Complex.I) r‖ ≤
        C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) / (1 + |r|) ∧
      ‖gammaFac (σ + y * Complex.I) r *
          (gfL (σ + y * Complex.I) r ^ 2 + gfL' (σ + y * Complex.I) r)‖ ≤
        C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) / (1 + |r|) ^ 2 := by sorry
