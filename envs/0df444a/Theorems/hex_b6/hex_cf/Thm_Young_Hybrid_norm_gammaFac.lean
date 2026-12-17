-- Prove2me | Theorems.hex_b6.hex_cf.Thm_Young_Hybrid_norm_gammaFac
-- name    : Young.Hybrid.norm_gammaFac
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:51.013673+00:00
-- url     : https://prove2.me/theorems/b6cf0616-1a45-5488-989e-3dd8dd9f1f88
-- title:
--   |gamma_s(r)| in terms of four values of Gamma on vertical lines
-- statement:
--   $|\gamma _s(r)|$ in terms of four values of $Γ$ on vertical lines.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaFactor`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaFactor.lean#L145-L172

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_gammaFac (σ y r : ℝ) :
    ‖gammaFac (σ + y * Complex.I) r‖ = Real.pi ^ (1 - 2 * σ) *
      (‖Complex.Gamma ((σ / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y + r) / 2 : ℝ) * Complex.I)‖) *
      (‖Complex.Gamma ((σ / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖ /
        ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + ((y - r) / 2 : ℝ) * Complex.I)‖) := by sorry
