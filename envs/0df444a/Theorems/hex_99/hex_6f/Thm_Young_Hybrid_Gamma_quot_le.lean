-- Prove2me | Theorems.hex_99.hex_6f.Thm_Young_Hybrid_Gamma_quot_le
-- name    : Young.Hybrid.Gamma_quot_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:51.089998+00:00
-- url     : https://prove2.me/theorems/996fd3ba-0c75-5f0f-8fce-594f5a8d82d3
-- title:
--   For 0 < sigma0 <= sigma <= 1/2, |Gamma(sigma/2 + ib)| / |Gamma((1-sigma)/2 + ib)| <= e^{K} (1 +...
-- statement:
--   For $0 < \sigma _0 \le  \sigma  \le  1/2$, $|Γ(\sigma /2 + ib)| / |Γ((1-\sigma )/2 + ib)| \le  e^{K} (1 + |b|)^{\sigma  - 1/2}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaFactor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaFactor.lean#L174-L222

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.Gamma_quot_le {σ₀ σ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀σ : σ₀ ≤ σ) (hσ : σ ≤ 1 / 2) (b : ℝ) :
    let K := 1 / (2 * (σ₀ / 2)) + (1 / (σ₀ / 2) ^ 3 + 1 / (σ₀ / 2) ^ 2) / 3 +
      Real.log (1 / 2 + 1) + Real.log (2 / (σ₀ / 2))
    ‖Complex.Gamma ((σ / 2 : ℝ) + b * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * Complex.I)‖ ≤
      Real.exp K * (1 + |b|) ^ (σ - 1 / 2) := by sorry
