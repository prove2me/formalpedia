-- Prove2me | Theorems.hex_d7.hex_5a.Thm_Kyprianou_Ch08_StageB_capRightContinuousMartingaleExpectationV1
-- name    : Kyprianou.Ch08.StageB.capRightContinuousMartingaleExpectationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:37:13.748248+00:00
-- url     : https://prove2.me/theorems/d75a9635-0d65-55f6-979f-0583d675c22a
-- title:
--   Expected discounted martingale at a capped stopping time
-- statement:
--   Right-continuous martingale optional sampling gives integrability and equality to its constant initial expectation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_84.hex_e1.Thm_Kyprianou_Ch03_boundedStoppingDensityEventV1
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.capRightContinuousMartingaleExpectationV1 {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m)
    (Y : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (H : ℝ → ℝ) (q a y : ℝ)
    (hτ : MeasureTheory.IsStoppingTime F τ)
    (hMart : Martingale (fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ)) * H (Y t w)) F P)
    (hRight : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (fun s : ℝ≥0 => Real.exp (-q * (s : ℝ)) * H (Y s w)) (Ici t) t)
    (hInit : ∀ᵐ w ∂P, Y 0 w = y)
    (n : ℕ) :
    let u := fun w => WithTop.recTopCoe (C := fun _ => ℝ≥0) n (fun t => min t n) (τ w)
    let f := fun w => Real.exp (-q * (u w : ℝ)) * H (Y (u w) w)
    Integrable f P ∧ (∫ w, f w ∂P) = H y := by sorry
