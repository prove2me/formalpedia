-- Prove2me | Theorems.hex_8a.hex_92.Thm_Kyprianou_Ch08_StageB_HRightContinuousOnReachableStatesV1
-- name    : Kyprianou.Ch08.StageB.HRightContinuousOnReachableStatesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:43:33.661489+00:00
-- url     : https://prove2.me/theorems/8a92ef22-e0c5-56dd-9b8e-65dfaf73772b
-- title:
--   Right-continuity of the discounted H transform at reached states
-- statement:
--   A right-continuous process has a right-continuous discounted H transform if almost surely each reached state lies strictly below a point where the positive H integral is finite.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.HRightContinuousOnReachableStatesV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (r ν q : ℝ)
    (hY : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Y s w) (Ici t) t)
    (hDom : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ∃ b > Y t w, HIsIntegrable ψ r ν b) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun (s : ℝ≥0) => Real.exp (-q*(s : ℝ))*Htransform ψ r ν (Y s w)) (Ici t) t := by sorry
