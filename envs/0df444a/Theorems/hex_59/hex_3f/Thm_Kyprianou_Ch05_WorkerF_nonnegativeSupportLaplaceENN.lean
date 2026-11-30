-- Prove2me | Theorems.hex_59.hex_3f.Thm_Kyprianou_Ch05_WorkerF_nonnegativeSupportLaplaceENN
-- name    : Kyprianou.Ch05.WorkerF.nonnegativeSupportLaplaceENN
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:37:17.750048+00:00
-- url     : https://prove2.me/theorems/593fdeeb-9c05-4cc0-942b-b3e724d39e6d
-- title:
--   nonnegativeSupportLaplaceENN
-- statement:
--   On nonnegative support the exponential is bounded by one, hence integrable for a finite measure; convert its integral to a nonnegative integral.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.nonnegativeSupportLaplaceENN
    (μ : Measure ℝ) [IsFiniteMeasure μ] (b : ℝ) (hb : 0 ≤ b)
    (hs : μ (Iio 0) = 0) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂μ) =
      ENNReal.ofReal (∫ z, Real.exp (-b*z) ∂μ) := by
  sorry
