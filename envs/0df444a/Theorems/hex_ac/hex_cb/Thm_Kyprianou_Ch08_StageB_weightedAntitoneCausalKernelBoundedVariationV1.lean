-- Prove2me | Theorems.hex_ac.hex_cb.Thm_Kyprianou_Ch08_StageB_weightedAntitoneCausalKernelBoundedVariationV1
-- name    : Kyprianou.Ch08.StageB.weightedAntitoneCausalKernelBoundedVariationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:08:15.137391+00:00
-- url     : https://prove2.me/theorems/accbd6c0-2442-5ec8-a778-c4ca5e1ce525
-- title:
--   A weighted causal antitone kernel has bounded variation
-- statement:
--   If a nonnegative integrable kernel is zero on the nonpositive half-line and decreases at positive arguments, multiplying it by the argument gives a function of bounded variation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.weightedAntitoneCausalKernelBoundedVariationV1 (K : ℝ → ℝ) (hI : Integrable K volume)
    (hp : ∀ x, 0 ≤ K x) (hz : ∀ x, x ≤ 0 → K x = 0)
    (hAnti : AntitoneOn K (Ioi (0 : ℝ))) :
    BoundedVariationOn (fun x : ℝ => x * K x) univ := by sorry
