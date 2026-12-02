-- Prove2me | Theorems.hex_65.hex_f2.Thm_SquareMaximality_Rectangle_Entropy_rationalKernel_continuous
-- name    : SquareMaximality.Rectangle.Entropy.rationalKernel_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:04:09.853454+00:00
-- url     : https://prove2.me/theorems/65f27f6f-2b60-5c19-b95b-6e555973a998
-- title:
--   Entropy: rational Kernel continuous
-- statement:
--   The Entropy construction uses the rational Kernel continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L52-L57
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L52-L57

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

theorem SquareMaximality.Rectangle.Entropy.rationalKernel_continuous :
    Continuous (Function.uncurry rationalKernel) := by sorry
