-- Prove2me | Theorems.hex_c5.hex_cd.Thm_Kyprianou_Ch08_StageB_nonnegative_killed_occupation_real_reward
-- name    : Kyprianou.Ch08.StageB.nonnegative_killed_occupation_real_reward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:33:34.755484+00:00
-- url     : https://prove2.me/theorems/c5cda773-9690-5063-a7b8-cb9eced8f30e
-- title:
--   Real expected killed occupation of a nonnegative reward
-- statement:
--   A setwise killed occupation law gives the integrable real-time reward of an arbitrary nonnegative measurable test that is bounded on the surviving states and integrable against the potential.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_04.hex_df.Thm_Kyprianou_Ch08_StageB_killed_occupation_lintegral_transport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open Set MeasureTheory Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.nonnegative_killed_occupation_real_reward {T Ω E : Type} [MeasurableSpace T] [MeasurableSpace Ω]
    [MeasurableSpace E] (μ : Measure T) (P : Measure Ω) [IsFiniteMeasure P] (U : Measure E)
    (Y : T × Ω → E) (C : Set (T × Ω)) (k : T → ℝ)
    (hY : Measurable Y) (hC : MeasurableSet C) (hk : Measurable k) (hkn : 0 ≤ k)
    (hU : ∀ A : Set E, MeasurableSet A → U A =
      ∫⁻ t, ENNReal.ofReal (k t) * P {w | (t,w) ∈ C ∧ Y (t,w) ∈ A} ∂μ)
    (f : E → ℝ) (hf : Measurable f) (hfn : 0 ≤ f) (hfi : Integrable f U)
    (B : ℝ) (hB : 0 ≤ B) (hBn : ∀ t w, (t,w) ∈ C → f (Y (t,w)) ≤ B) :
    let g := fun t => k t * ∫ w in {w | (t,w) ∈ C}, f (Y (t,w)) ∂P
    Integrable g μ ∧ (∫ t, g t ∂μ) = ∫ y, f y ∂U := by sorry
