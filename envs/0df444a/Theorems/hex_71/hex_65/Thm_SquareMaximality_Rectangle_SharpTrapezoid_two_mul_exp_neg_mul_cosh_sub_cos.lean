-- Prove2me | Theorems.hex_71.hex_65.Thm_SquareMaximality_Rectangle_SharpTrapezoid_two_mul_exp_neg_mul_cosh_sub_cos
-- name    : SquareMaximality.Rectangle.SharpTrapezoid.two_mul_exp_neg_mul_cosh_sub_cos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:07:24.598259+00:00
-- url     : https://prove2.me/theorems/7165374e-0dca-5ec9-9834-8b13bcf19e37
-- title:
--   Sharp Trapezoid: two mul exp neg mul cosh sub cos
-- statement:
--   The Sharp Trapezoid construction uses the two mul exp neg mul cosh sub cos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L69-L81
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/SharpTrapezoid.lean#L69-L81

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy

theorem SquareMaximality.Rectangle.SharpTrapezoid.two_mul_exp_neg_mul_cosh_sub_cos (z t : ℝ) :
    2 * Real.exp (-z) * (Real.cosh z - Real.cos t) =
      1 - 2 * Real.exp (-z) * Real.cos t + Real.exp (-2 * z) := by sorry
