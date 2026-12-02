-- Prove2me | Theorems.hex_81.hex_0f.Thm_DeGiorgi_SmoothApproximationInternal_exists_norm_bound_on_compact
-- name    : DeGiorgi.SmoothApproximationInternal.exists_norm_bound_on_compact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:00.01188+00:00
-- url     : https://prove2.me/theorems/810f4dd4-3f87-599e-9367-2062cb4701d1
-- title:
--   Smooth Approximation Internal: exists norm bound on compact
-- statement:
--   The Smooth Approximation Internal construction uses the exists norm bound on compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L790-L798
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L790-L798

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

theorem DeGiorgi.SmoothApproximationInternal.exists_norm_bound_on_compact
    {f : E → ℝ} {K U : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hcont : ContinuousOn f U) :
    ∃ C : ℝ, ∀ x ∈ K, ‖f x‖ ≤ C := by sorry
