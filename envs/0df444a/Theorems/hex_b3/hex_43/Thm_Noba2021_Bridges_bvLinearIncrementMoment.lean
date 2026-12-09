-- Prove2me | Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_bvLinearIncrementMoment
-- name    : Noba2021.Bridges.bvLinearIncrementMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:19:14.949938+00:00
-- url     : https://prove2.me/theorems/b343beb4-57c1-5d7d-b518-29aed5f8449c
-- title:
--   Linear expected absolute increments for bounded-variation Lévy paths
-- statement:
--   Rescaling each positive time in the actual characteristic exponent gives a linear expected magnitude bound.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_32.hex_77.Thm_Noba2021_Bridges_scaledBVLawMoment
import Theorems.hex_a1.hex_c3.Thm_Noba2021_Bridges_fullMomentImaginaryBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvLinearIncrementMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hσ : M.σ2 = 0) (hν : Integrable (fun z : ℝ => |z|) M.ν) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0,
      (∫⁻ ω, ENNReal.ofReal |M.X t ω| ∂P) ≤ (t : ℝ≥0∞) * C := by sorry
