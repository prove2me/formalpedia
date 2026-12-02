-- Prove2me | Theorems.hex_95.hex_09.Thm_DeGiorgi_SmoothApproximationInternal_exists_fderiv_bound_on_compact
-- name    : DeGiorgi.SmoothApproximationInternal.exists_fderiv_bound_on_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:37.327547+00:00
-- url     : https://prove2.me/theorems/9509e52c-a2a5-5e7f-9c6e-71f26daf3e3e
-- title:
--   Smooth Approximation Internal: exists fderiv bound on compact
-- statement:
--   The Smooth Approximation Internal construction uses the exists fderiv bound on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L776-L787
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L776-L787

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.exists_fderiv_bound_on_compact
    {f : E → ℝ} {K U : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hcd : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C := by sorry
