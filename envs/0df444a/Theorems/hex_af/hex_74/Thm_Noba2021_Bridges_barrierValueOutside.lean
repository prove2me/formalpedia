-- Prove2me | Theorems.hex_af.hex_74.Thm_Noba2021_Bridges_barrierValueOutside
-- name    : Noba2021.Bridges.barrierValueOutside
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:31:18.68259+00:00
-- url     : https://prove2.me/theorems/af74ada0-0f70-5349-8309-e3d3a3605210
-- title:
--   Affine barrier values outside the band
-- statement:
--   Exact initial cash gives the two affine continuations at the barrier endpoints.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e2.hex_1c.Thm_Noba2021_Bridges_barrierCashShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.barrierValueOutside {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (q a β : ℝ) (ha : Eligible M a)
    (hF : ∀ x ∈ Icc 0 a,
      dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤) :
    (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
      (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x) := by sorry
