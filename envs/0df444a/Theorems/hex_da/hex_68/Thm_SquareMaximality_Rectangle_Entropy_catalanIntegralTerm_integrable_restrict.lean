-- Prove2me | Theorems.hex_da.hex_68.Thm_SquareMaximality_Rectangle_Entropy_catalanIntegralTerm_integrable_restrict
-- name    : SquareMaximality.Rectangle.Entropy.catalanIntegralTerm_integrable_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:47.881153+00:00
-- url     : https://prove2.me/theorems/da687da7-a18d-54e0-9bac-46d4b99232cc
-- title:
--   Entropy: catalan Integral Term integrable restrict
-- statement:
--   The Entropy construction uses the catalan Integral Term integrable restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L367-L370
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L367-L370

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

theorem SquareMaximality.Rectangle.Entropy.catalanIntegralTerm_integrable_restrict (n : ℕ) :
    Integrable (catalanIntegralTerm n) (volume.restrict (Ioc (0 : ℝ) 1)) := by sorry
