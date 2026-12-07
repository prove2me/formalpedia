-- Prove2me | Theorems.hex_68.hex_1c.Thm_Kyprianou_Ch10_LampertiRepair_real_killed_level_tests_to_nonnegative
-- name    : Kyprianou.Ch10.LampertiRepair.real_killed_level_tests_to_nonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:58:42.672337+00:00
-- url     : https://prove2.me/theorems/681c6bb8-9063-52de-8a85-8be1c88acb64
-- title:
--   A finite real exponential test gives the identical nonnegative test
-- statement:
--   Use integrability and positivity to convert the two restricted real integrals without discarding infinite measures.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.real_killed_level_tests_to_nonnegative {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S R A : Set Ω)
    (X Y : Ω → ℝ) (q C : ℝ)
    (hX : Integrable (S.indicator (fun w => Real.exp (-q * X w))) (P.restrict A))
    (hY : Integrable (R.indicator (fun w => Real.exp (-q * Y w))) (P.restrict A))
    (hTest :
      (∫ w in A, R.indicator (fun w => Real.exp (-q * Y w)) w ∂P) =
        Real.exp C * ∫ w in A, S.indicator (fun w => Real.exp (-q * X w)) w ∂P) :
    (∫⁻ w in A, R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Y w))) w ∂P) =
      ∫⁻ w in A, S.indicator (fun w => ENNReal.ofReal (Real.exp (C - q * X w))) w ∂P := by sorry
