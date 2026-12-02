-- Prove2me | Theorems.hex_d1.hex_99.Thm_DeGiorgi_SmoothApproximationInternal_norm_fderiv_mul_le
-- name    : DeGiorgi.SmoothApproximationInternal.norm_fderiv_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:34.886683+00:00
-- url     : https://prove2.me/theorems/d1994832-0d4b-511c-860c-93922e236d0f
-- title:
--   Smooth Approximation Internal: norm fderiv mul le
-- statement:
--   The Smooth Approximation Internal construction uses the norm fderiv mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L166-L180
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L166-L180

import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.norm_fderiv_mul_le
    {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤
      |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by sorry
