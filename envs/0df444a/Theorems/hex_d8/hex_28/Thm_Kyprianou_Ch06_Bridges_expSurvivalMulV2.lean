-- Prove2me | Theorems.hex_d8.hex_28.Thm_Kyprianou_Ch06_Bridges_expSurvivalMulV2
-- name    : Kyprianou.Ch06.Bridges.expSurvivalMulV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:08:25.58616+00:00
-- url     : https://prove2.me/theorems/d828c828-c3d0-5a7a-94aa-84c3aeb12875
-- title:
--   Exponential survival is multiplicative
-- statement:
--   The exponential survival function splits over sums: S(s+t)=S(s)S(t). Needed for stationary independent increments of survival in Theorem 6.15.
-- source:
--   Kyprianou (2006), Theorem 6.15, survival semigroup; supporting lemma for stoppedRegenerativeExcursionMeasureCharacterisationV2.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.expSurvivalMulV2
    (q s t : Real) :
    ENNReal.ofReal (Real.exp (-q * (s + t))) =
      ENNReal.ofReal (Real.exp (-q * s)) * ENNReal.ofReal (Real.exp (-q * t)) := by sorry
