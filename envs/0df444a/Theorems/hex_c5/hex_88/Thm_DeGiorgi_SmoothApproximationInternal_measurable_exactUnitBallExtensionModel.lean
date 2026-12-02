-- Prove2me | Theorems.hex_c5.hex_88.Thm_DeGiorgi_SmoothApproximationInternal_measurable_exactUnitBallExtensionModel
-- name    : DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallExtensionModel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:22.17816+00:00
-- url     : https://prove2.me/theorems/c5884d3e-d13f-5f92-b4d8-7ec61b0b4790
-- title:
--   Smooth Approximation Internal: measurable exact Unit Ball Extension Model
-- statement:
--   The Smooth Approximation Internal construction uses the measurable exact Unit Ball Extension Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L558-L564
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L558-L564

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

theorem DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallExtensionModel
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (exactUnitBallExtensionModel (d := d) ψ) := by sorry
