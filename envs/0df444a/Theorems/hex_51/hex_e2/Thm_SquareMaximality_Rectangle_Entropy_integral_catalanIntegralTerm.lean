-- Prove2me | Theorems.hex_51.hex_e2.Thm_SquareMaximality_Rectangle_Entropy_integral_catalanIntegralTerm
-- name    : SquareMaximality.Rectangle.Entropy.integral_catalanIntegralTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:38.13448+00:00
-- url     : https://prove2.me/theorems/51e29eb2-60d9-5e09-87c8-bfe74677577a
-- title:
--   Entropy: integral catalan Integral Term
-- statement:
--   The Entropy construction uses the integral catalan Integral Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L326-L334
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L326-L334

import Definitions.hex_04.hex_da.Def_SquareMaximality_Rectangle_Trapezoid
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Entropy
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid

theorem SquareMaximality.Rectangle.Entropy.integral_catalanIntegralTerm (n : ℕ) :
    (∫ u in (0 : ℝ)..1, catalanIntegralTerm n u) =
      (-1 : ℝ) ^ n / ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by sorry
