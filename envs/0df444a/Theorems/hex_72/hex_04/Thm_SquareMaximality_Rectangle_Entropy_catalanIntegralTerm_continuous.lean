-- Prove2me | Theorems.hex_72.hex_04.Thm_SquareMaximality_Rectangle_Entropy_catalanIntegralTerm_continuous
-- name    : SquareMaximality.Rectangle.Entropy.catalanIntegralTerm_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:37.671373+00:00
-- url     : https://prove2.me/theorems/7204c35c-1acd-585a-a4e1-c1e0c194045e
-- title:
--   Entropy: catalan Integral Term continuous
-- statement:
--   The Entropy construction uses the catalan Integral Term continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L313-L316
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L313-L316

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

theorem SquareMaximality.Rectangle.Entropy.catalanIntegralTerm_continuous (n : ℕ) :
    Continuous (catalanIntegralTerm n) := by sorry
