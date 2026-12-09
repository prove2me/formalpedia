-- Prove2me | Theorems.hex_5d.hex_52.Thm_Noba2021_Bridges_verifyBarrierFromNonnegativeBound
-- name    : Noba2021.Bridges.verifyBarrierFromNonnegativeBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:58:51.642395+00:00
-- url     : https://prove2.me/theorems/5d52efe2-1c1e-5c4e-b8a9-aaa8b962b303
-- title:
--   Optimality from a nonnegative verification bound
-- statement:
--   Attainment and the affine extension give optimality on the full real line.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_92.hex_e3.Thm_Noba2021_Bridges_extendVerificationToNegativeReserve
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.verifyBarrierFromNonnegativeBound {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a β : ℝ) (ha : Eligible M a)
    (hf : ∀ x, Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧
      injectionNPV P q (barrier M a x) < ⊤)
    (hpos : ∀ x ≥ 0, optimalValue M q β x ≤ (v M q β a x : EReal))
    (hneg : ∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) :
    Eligible M a ∧ ∀ x : ℝ,
      Admissible M q x (barrier M a x) ∧
      value P q β (barrier M a x) = (v M q β a x : EReal) ∧
      optimalValue M q β x = value P q β (barrier M a x) := by sorry
