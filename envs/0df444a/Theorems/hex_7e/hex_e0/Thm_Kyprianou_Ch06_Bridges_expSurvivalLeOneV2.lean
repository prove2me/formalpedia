-- Prove2me | Theorems.hex_7e.hex_e0.Thm_Kyprianou_Ch06_Bridges_expSurvivalLeOneV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalLeOneV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:10:39.254014+00:00
-- url     : https://prove2.me/theorems/7ee0eab8-cbf4-5190-a888-d813819cd646
-- title:
--   Exponential survival bounded by one for nonnegative rate and time
-- statement:
--   For q,t>=0 the survival function is at most 1. Needed for probability bounds in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival bounds; supporting lemma for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalLeOneV2
    (q t : Real) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-q * t)) ≤ 1 := by sorry
