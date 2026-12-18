-- Prove2me | Theorems.hex_73.hex_c5.Thm_SellSuppInfo_fTwo_zero
-- name    : SellSuppInfo.fTwo_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:56:12.736488+00:00
-- url     : https://prove2.me/theorems/73c5a5fe-e427-56af-8bc9-0b170f72f2a0
-- title:
--   The lower boundary of the two-type value set at zero
-- statement:
--   For any two private signals, the lowest high-type value consistent with zero low-type value and the high-type constraint in (14) is $$f(0)=0.$$ This identifies the intercept used in the exclusion condition.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, equation (14), p. 24, and proof of Theorem 2(i), pp. 43–44.

import Definitions.hex_38.hex_55.Def_SellSuppInfo_TwoType
open SellSuppInfo

theorem SellSuppInfo.fTwo_zero {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A) (πL πH : Signal Ω) : fTwo D πL πH 0 = 0 := by sorry
