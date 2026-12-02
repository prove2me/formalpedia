-- Prove2me | Theorems.hex_5a.hex_2b.Thm_DeGiorgi_SmoothApproximationInternal_isCompact_sphereOneControl
-- name    : DeGiorgi.SmoothApproximationInternal.isCompact_sphereOneControl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:02.784158+00:00
-- url     : https://prove2.me/theorems/5a2b20fc-ec0d-5423-83cf-d50261a61e12
-- title:
--   Smooth Approximation Internal: is Compact sphere One Control
-- statement:
--   The Smooth Approximation Internal construction uses the is Compact sphere One Control property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L754-L762
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L754-L762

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

theorem DeGiorgi.SmoothApproximationInternal.isCompact_sphereOneControl : IsCompact (sphereOneControl (d := d)) := by sorry
