-- Prove2me | Theorems.hex_83.hex_58.Thm_DeGiorgi_SmoothApproximationInternal_sphereOneBlend_eq_zero_of_mem_ball
-- name    : DeGiorgi.SmoothApproximationInternal.sphereOneBlend_eq_zero_of_mem_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:12:33.70381+00:00
-- url     : https://prove2.me/theorems/8358af36-4184-5972-b326-6f355a70a8f1
-- title:
--   Smooth Approximation Internal: sphere One Blend eq zero of mem ball
-- statement:
--   The Smooth Approximation Internal construction uses the sphere One Blend eq zero of mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L44-L51
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L44-L51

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

theorem DeGiorgi.SmoothApproximationInternal.sphereOneBlend_eq_zero_of_mem_ball {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : x ∈ Metric.ball (0 : E) (1 - ε)) :
    sphereOneBlend (d := d) ε x = 0 := by sorry
