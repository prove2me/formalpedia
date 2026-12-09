-- Prove2me | Theorems.hex_b9.hex_56.Thm_Noba2021_Bridges_barrierValueContinuityFromFiniteCash
-- name    : Noba2021.Bridges.barrierValueContinuityFromFiniteCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:50:53.01069+00:00
-- url     : https://prove2.me/theorems/b956eb95-6cde-5378-b2e6-45e4a037fa7b
-- title:
--   Continuous barrier value with finite cash
-- statement:
--   The value on the band is Lipschitz and the initial affine extensions join continuously.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_af.hex_74.Thm_Noba2021_Bridges_barrierValueOutside
import Theorems.hex_94.hex_db.Thm_Noba2021_Bridges_barrierValueLipschitzWithin
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierValueContinuityFromFiniteCash {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q a β : ℝ) (hq : 0 ≤ q) (ha : Eligible M a)
    (hF : ∀ x ∈ Icc 0 a,
      dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤) :
    Continuous (v M q β a) ∧
      (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
      (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) := by sorry
