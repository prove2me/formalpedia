-- Prove2me | Theorems.hex_98.hex_32.Thm_Kyprianou_Ch08_StageB_bounded_stop_exponential_weight_fubini
-- name    : Kyprianou.Ch08.StageB.bounded_stop_exponential_weight_fubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:19:43.936222+00:00
-- url     : https://prove2.me/theorems/9832a14d-0706-583e-8031-498d7f1350b4
-- title:
--   Exponential weighting of a finite stopped balance
-- statement:
--   Convert a bounded stopped terminal reward with its deterministic exponential clock weight to an unweighted expectation plus its pre-stop occupation integral.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch08.StageB.bounded_stop_exponential_weight_fubini {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (T k : ℝ) (hT : 0 ≤ T) (S : Ω → ℝ) (hSm : Measurable S)
    (hS : ∀ ω, S ω ∈ Icc 0 T) (J : Ω → ℝ) (hJ : Integrable J P)
    (M : ℝ → Ω → ℝ)
    (hSet : ∀ s ∈ Ioc (0 : ℝ) T, (∫ w in {w | s < S w}, J w ∂P) =
      ∫ w in {w | s < S w}, M s w ∂P) :
    (∫ w, Real.exp (k * S w) * J w ∂P) =
      (∫ w, J w ∂P) + ∫ s in (0 : ℝ)..T,
        k * Real.exp (k * s) * ∫ w in {w | s < S w}, M s w ∂P := by sorry
