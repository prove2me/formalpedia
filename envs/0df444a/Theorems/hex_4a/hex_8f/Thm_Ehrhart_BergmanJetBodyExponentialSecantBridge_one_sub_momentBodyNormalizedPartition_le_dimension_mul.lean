-- Prove2me | Theorems.hex_4a.hex_8f.Thm_Ehrhart_BergmanJetBodyExponentialSecantBridge_one_sub_momentBodyNormalizedPartition_le_dimension_mul
-- name    : Ehrhart.BergmanJetBodyExponentialSecantBridge.one_sub_momentBodyNormalizedPartition_le_dimension_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:12.329469+00:00
-- url     : https://prove2.me/theorems/4a8f46f2-f8ac-4e5c-8034-f32e8cafb7e3
-- title:
--   Ehrhart.BergmanJetBodyExponentialSecantBridge.one_sub_momentBodyNormalizedPartition_le_dimension_mul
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
open Ehrhart.BergmanJetBodyExponentialSecantBridge
open Set Function Filter MeasureTheory
open TorusCharacters WeightedTorusHilbert JetEnvelopeSlopeConvergence LogPartitionConvexity
open BergmanJetPartitionEndpoint BergmanJetTorusRightSlopeGibbsBridge
open BergmanJetBodyLogPartitionSharpGrowth
open scoped BigOperators ENNReal Topology

theorem Ehrhart.BergmanJetBodyExponentialSecantBridge.one_sub_momentBodyNormalizedPartition_le_dimension_mul
    {n : ℕ} (K : CenteredBody n)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - momentBodyNormalizedPartition
      K (0 : LogSpace n) t ≤ (n : ℝ) * t := by sorry
