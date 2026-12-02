-- Prove2me | Theorems.hex_79.hex_6f.Thm_DeGiorgi_SmoothApproximationInternal_measurable_exactUnitBallShellOrZero
-- name    : DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallShellOrZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:55.014134+00:00
-- url     : https://prove2.me/theorems/796f912b-963f-565a-82d3-dcd7c721d74d
-- title:
--   Smooth Approximation Internal: measurable exact Unit Ball Shell Or Zero
-- statement:
--   The Smooth Approximation Internal construction uses the measurable exact Unit Ball Shell Or Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L547-L555
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L547-L555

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

theorem DeGiorgi.SmoothApproximationInternal.measurable_exactUnitBallShellOrZero
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    Measurable (exactUnitBallShellOrZero (d := d) ψ) := by sorry
