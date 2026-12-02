-- Prove2me | Theorems.hex_b6.hex_af.Thm_SquareMaximality_Rectangle_Entropy_arsinhSinIntegral_eq_parameterDouble
-- name    : SquareMaximality.Rectangle.Entropy.arsinhSinIntegral_eq_parameterDouble
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:03:16.415479+00:00
-- url     : https://prove2.me/theorems/b6af48a9-7506-50e5-94bf-c6f04015d1e1
-- title:
--   Entropy: arsinh Sin Integral eq parameter Double
-- statement:
--   The `arsinh` integral is an absolutely integrable parameter double
--   integral.  This is the Fubini step in the parameter argument.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L105-L135
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Entropy.lean#L105-L135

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

theorem SquareMaximality.Rectangle.Entropy.arsinhSinIntegral_eq_parameterDouble :
    (∫ θ in (0 : ℝ)..Real.pi / 2, Real.arsinh (Real.sin θ)) =
      ∫ u in (0 : ℝ)..1,
        ∫ θ in (0 : ℝ)..Real.pi / 2, parameterKernel u θ := by sorry
