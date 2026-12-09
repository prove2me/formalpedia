-- Prove2me | Theorems.hex_94.hex_db.Thm_Noba2021_Bridges_barrierValueLipschitzWithin
-- name    : Noba2021.Bridges.barrierValueLipschitzWithin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:45:14.460142+00:00
-- url     : https://prove2.me/theorems/94db35c7-9bba-567b-a187-886fc36536c7
-- title:
--   Barrier value is Lipschitz within the band
-- statement:
--   The starting-reserve comparison bounds the expected cash differences and hence the value difference.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Theorems.hex_d9.hex_01.Thm_Noba2021_Bridges_cashDifferenceExpectedBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierValueLipschitzWithin {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q a β : ℝ) (hq : 0 ≤ q) (ha : 0 < a)
    (hF : ∀ x ∈ Icc 0 a,
      dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤) :
    LipschitzOnWith (Real.toNNReal (1+|β|)) (v M q β a) (Icc 0 a) := by sorry
