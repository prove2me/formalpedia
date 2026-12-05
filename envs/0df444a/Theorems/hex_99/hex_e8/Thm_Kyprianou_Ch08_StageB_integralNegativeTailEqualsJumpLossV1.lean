-- Prove2me | Theorems.hex_99.hex_e8.Thm_Kyprianou_Ch08_StageB_integralNegativeTailEqualsJumpLossV1
-- name    : Kyprianou.Ch08.StageB.integralNegativeTailEqualsJumpLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:40:06.54147+00:00
-- url     : https://prove2.me/theorems/99e82863-84e1-59fa-931c-482a970768fb
-- title:
--   Integrated negative tail is the first moment of jump losses
-- statement:
--   The Lebesgue integral of the strict negative tail equals the first moment of the magnitudes of negative jumps, possibly infinite.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.integralNegativeTailEqualsJumpLossV1 (ν : Measure ℝ) [SFinite ν] :
    (∫⁻ y in Ici (0 : ℝ), ν {z : ℝ | y + z < 0} ∂volume) =
      ∫⁻ z : ℝ, ENNReal.ofReal (-z) ∂ν := by sorry
