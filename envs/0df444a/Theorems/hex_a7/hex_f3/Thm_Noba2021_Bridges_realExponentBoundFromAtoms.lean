-- Prove2me | Theorems.hex_a7.hex_f3.Thm_Noba2021_Bridges_realExponentBoundFromAtoms
-- name    : Noba2021.Bridges.realExponentBoundFromAtoms
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:53:51.799661+00:00
-- url     : https://prove2.me/theorems/a7f3cffd-2aae-5ed5-b88a-cbee89e641ef
-- title:
--   Linear atom deficit bounds the real Lévy exponent
-- statement:
--   Differentiate the real characteristic bound at zero from the right.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_1a.hex_d6.Thm_Noba2021_Bridges_characteristicAtomDeficit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.realExponentBoundFromAtoms {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (B : ℝ≥0) (hB : ∀ t : ℝ≥0, P {ω | M.X t ω ≠ 0} ≤ (B:ℝ≥0∞)*(t:ℝ≥0∞)) :
    ∀ ξ : ℝ, (M.σ2:ℝ)*ξ^2/2 + ∫ z, (1-Real.cos (ξ*z)) ∂M.ν ≤ 2*(B:ℝ) := by sorry
