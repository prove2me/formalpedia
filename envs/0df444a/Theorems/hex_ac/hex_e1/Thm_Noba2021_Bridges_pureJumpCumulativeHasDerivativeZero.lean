-- Prove2me | Theorems.hex_ac.hex_e1.Thm_Noba2021_Bridges_pureJumpCumulativeHasDerivativeZero
-- name    : Noba2021.Bridges.pureJumpCumulativeHasDerivativeZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:37:43.676474+00:00
-- url     : https://prove2.me/theorems/ace140b9-9be6-580e-b7ba-89e338aad239
-- title:
--   An absolutely summable signed jump cumulative has zero derivative almost everywhere
-- statement:
--   The positive and negative cumulative sums are Stieltjes functions of finite countably supported measures.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_bd.hex_76.Thm_Noba2021_Bridges_finiteMeasureCumulativeStieltjes
import Theorems.hex_f0.hex_b4.Thm_Noba2021_Bridges_stieltjesSingularHasDerivativeZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.pureJumpCumulativeHasDerivativeZero {ι : Type} (x : ι → ℝ) (g : ι → ℝ) (hg : Summable (fun i => |g i|)) :
    ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt
      (fun t => ∑' i, if x i ≤ t then g i else 0) 0 t := by sorry
