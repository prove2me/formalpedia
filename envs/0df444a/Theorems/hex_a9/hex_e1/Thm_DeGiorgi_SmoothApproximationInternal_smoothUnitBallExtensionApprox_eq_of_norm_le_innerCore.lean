-- Prove2me | Theorems.hex_a9.hex_e1.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore
-- name    : DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:13:44.239296+00:00
-- url     : https://prove2.me/theorems/a9e1b0f9-485b-5e94-9e00-0d0e2658585c
-- title:
--   Smooth Approximation Internal: smooth Unit Ball Extension Approx eq of norm le inner Core
-- statement:
--   The Smooth Approximation Internal construction uses the smooth Unit Ball Extension Approx eq of norm le inner Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L196-L206
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothCore.lean#L196-L206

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

theorem DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_of_norm_le_innerCore {ε : ℝ}
    (hε : 0 < ε) {ψ : E → ℝ} {x : E}
    (hx : ‖x‖ ≤ 1 - ε) :
    smoothUnitBallExtensionApprox (d := d) ε ψ x = unitBallExtension (d := d) ψ x := by sorry
