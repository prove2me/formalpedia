-- Prove2me | Theorems.hex_73.hex_6f.Thm_Ehrhart_BergmanJetSpatialSmoothing_supportFunction_realLogCoordinate_sub_le
-- name    : Ehrhart.BergmanJetSpatialSmoothing.supportFunction_realLogCoordinate_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:58.667884+00:00
-- url     : https://prove2.me/theorems/736f906a-ea84-4be1-89b2-9ff31849f92f
-- title:
--   Ehrhart.BergmanJetSpatialSmoothing.supportFunction_realLogCoordinate_sub_le
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | EhrhartVolumeInequality | external Lean 4.33.1 validation; bundle SHA256 7150ea60aef8441515028279454832b05d0f964f3966505d147b2c1d8afe9763

import Mathlib
import Definitions.hex_cf.hex_c0.Def_EhrhartVolumeInequality
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] _p2m_local_instance_3610026555_5
noncomputable section
open Ehrhart
open Set MeasureTheory
open scoped BigOperators ENNReal
open Ehrhart.BergmanJetSpatialSmoothing
open Set Function Filter MeasureTheory
open TorusCharacters BergmanDiagonalBasisIndependence ArbitraryBodySmoothConvexPotentialBridge
open scoped BigOperators Topology Convolution ContDiff

theorem Ehrhart.BergmanJetSpatialSmoothing.supportFunction_realLogCoordinate_sub_le
    {n : ℕ} (K : CenteredBody n)
    {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∀ u ∈ K.carrier, ‖u‖ ≤ R)
    (z y : LogSpace n) :
    SupportFunction.supportFunction K.carrier
        (realLogCoordinate (z - y)) ≤
      SupportFunction.supportFunction K.carrier
          (realLogCoordinate z) +
        ((n : ℝ) * R) * (2 * ‖y‖) := by sorry
