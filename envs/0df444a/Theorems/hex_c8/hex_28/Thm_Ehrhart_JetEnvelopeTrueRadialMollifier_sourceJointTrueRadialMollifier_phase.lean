-- Prove2me | Theorems.hex_c8.hex_28.Thm_Ehrhart_JetEnvelopeTrueRadialMollifier_sourceJointTrueRadialMollifier_phase
-- name    : Ehrhart.JetEnvelopeTrueRadialMollifier.sourceJointTrueRadialMollifier_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:58.667884+00:00
-- url     : https://prove2.me/theorems/c828caac-18eb-499b-b642-515c4f15fb69
-- title:
--   Ehrhart.JetEnvelopeTrueRadialMollifier.sourceJointTrueRadialMollifier_phase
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
open Ehrhart.JetEnvelopeTrueRadialMollifier
open Set Filter Function MeasureTheory Metric
open JetEnvelopeGlobalPlurisubharmonic
open scoped BigOperators Topology ENNReal InnerProductSpace Convolution ContDiff
attribute [local instance] Ehrhart.JetEnvelopeTrueRadialMollifier.sourceJointCoverVolume_isAddHaar

theorem Ehrhart.JetEnvelopeTrueRadialMollifier.sourceJointTrueRadialMollifier_phase {n : ℕ}
    (k : ℕ) (u : ℂ) (hu : ‖u‖ = 1)
    (q : SourceJointComplexCover n) :
    sourceJointTrueRadialMollifier n k (u • q) =
      sourceJointTrueRadialMollifier n k q := by sorry
