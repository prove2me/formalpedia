-- Prove2me | Theorems.hex_91.hex_18.Thm_Ehrhart_JetEnvelopeGlobalPlurisubharmonicClosure_isOpenMap_sourceJointCoverExp
-- name    : Ehrhart.JetEnvelopeGlobalPlurisubharmonicClosure.isOpenMap_sourceJointCoverExp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:58.667884+00:00
-- url     : https://prove2.me/theorems/9118a4cf-3b29-4a9d-a397-3193c3028257
-- title:
--   Ehrhart.JetEnvelopeGlobalPlurisubharmonicClosure.isOpenMap_sourceJointCoverExp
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
open Ehrhart.JetEnvelopeGlobalPlurisubharmonicClosure
open Set Filter Function MeasureTheory Metric
open ActualJetUpperEnvelope ActualJetPlurisubharmonicEnvelope ActualJetPlurisubharmonicClosure
open JetEnvelopeGlobalPlurisubharmonic
open scoped BigOperators Topology ENNReal InnerProductSpace

theorem Ehrhart.JetEnvelopeGlobalPlurisubharmonicClosure.isOpenMap_sourceJointCoverExp (n : ℕ) :
    IsOpenMap (sourceJointCoverExp (n := n)) := by sorry
