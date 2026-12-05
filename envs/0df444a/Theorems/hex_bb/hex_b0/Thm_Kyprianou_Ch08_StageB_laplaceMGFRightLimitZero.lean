-- Prove2me | Theorems.hex_bb.hex_b0.Thm_Kyprianou_Ch08_StageB_laplaceMGFRightLimitZero
-- name    : Kyprianou.Ch08.StageB.laplaceMGFRightLimitZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:18.039804+00:00
-- url     : https://prove2.me/theorems/bbb02d4d-5b24-5cc3-ac0c-885c75d49425
-- title:
--   Right continuity of an MGF at zero
-- statement:
--   If a real random variable has an integrable exponential moment at one, its moment-generating function tends to one as the nonnegative argument decreases to zero.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

/-- The moment generating function is right continuous at zero when
    the random variable has a finite exponential moment at one. -/

theorem Kyprianou.Ch08.StageB.laplaceMGFRightLimitZero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hM : Measurable Y)
    (hI : Integrable (fun w => Real.exp (Y w)) P) :
    Tendsto (fun b : ℝ => ∫ w, Real.exp (b*Y w) ∂P)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by sorry
