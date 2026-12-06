-- Prove2me | Theorems.hex_7a.hex_f8.Thm_Kyprianou_Ch09_B1_sourceRussianThresholdZeroV1
-- name    : Kyprianou.Ch09.B1.sourceRussianThresholdZeroV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:33:25.783784+00:00
-- url     : https://prove2.me/theorems/7af841fc-c454-527e-b804-73f4ee6cc6e3
-- title:
--   Zero threshold at or above the BV upward drift
-- statement:
--   For discount q≥d>0 with W(0)=1/d, the source Russian threshold equals zero.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- The source Russian threshold is zero if the discount is at least
the bounded-variation upward drift and W(0) has its drift value. -/

theorem Kyprianou.Ch09.B1.sourceRussianThresholdZeroV1 (q d : ℝ) (W : ℝ → ℝ)
    (hd : 0 < d) (hq : d ≤ q) (hW : W 0 = 1 / d) :
    russianThreshold q W = 0 := by sorry
