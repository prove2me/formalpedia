-- Prove2me | Theorems.hex_59.hex_f0.Thm_DeGiorgi_SmoothApproximationInternal_ae_eq_exactUnitBallExtensionGrad
-- name    : DeGiorgi.SmoothApproximationInternal.ae_eq_exactUnitBallExtensionGrad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:47.038937+00:00
-- url     : https://prove2.me/theorems/59f087d2-efcc-55d1-bf4b-fc6a6416eaf9
-- title:
--   Smooth Approximation Internal: ae eq exact Unit Ball Extension Grad
-- statement:
--   The Smooth Approximation Internal construction uses the ae eq exact Unit Ball Extension Grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L629-L640
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L629-L640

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

theorem DeGiorgi.SmoothApproximationInternal.ae_eq_exactUnitBallExtensionGrad
    {ψ : E → ℝ} :
    exactUnitBallExtensionGrad (d := d) ψ =ᵐ[volume]
      smoothUnitBallExtensionGrad (d := d) ψ := by sorry
