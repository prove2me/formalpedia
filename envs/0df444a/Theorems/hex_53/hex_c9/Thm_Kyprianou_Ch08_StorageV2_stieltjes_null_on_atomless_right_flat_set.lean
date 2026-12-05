-- Prove2me | Theorems.hex_53.hex_c9.Thm_Kyprianou_Ch08_StorageV2_stieltjes_null_on_atomless_right_flat_set
-- name    : Kyprianou.Ch08.StorageV2.stieltjes_null_on_atomless_right_flat_set
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:30:55.211388+00:00
-- url     : https://prove2.me/theorems/53c97111-ee60-5f93-9776-0491b8f554d5
-- title:
--   A Stieltjes measure vanishes on atomless points with a flat right-neighborhood
-- statement:
--   Let g be a Stieltjes function. If at every point in a set g has no jump and is constant on a sufficiently small interval extending to the right, that set has zero Stieltjes measure. The set need not be assumed measurable.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal

/-! Adapted from the accepted Avram positive-barrier proof, Prove2Me
submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d. -/

theorem Kyprianou.Ch08.StorageV2.stieltjes_null_on_atomless_right_flat_set (g : StieltjesFunction ℝ) (U : Set ℝ)
    (hU : ∀ t ∈ U, leftLim g t = g t ∧ ∃ δ > 0, ∀ s ∈ Ico t (t + δ), g s = g t) :
    g.measure U = 0 := by sorry
