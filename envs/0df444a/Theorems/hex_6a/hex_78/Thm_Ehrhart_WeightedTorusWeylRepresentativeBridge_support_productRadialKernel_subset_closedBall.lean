-- Prove2me | Theorems.hex_6a.hex_78.Thm_Ehrhart_WeightedTorusWeylRepresentativeBridge_support_productRadialKernel_subset_closedBall
-- name    : Ehrhart.WeightedTorusWeylRepresentativeBridge.support_productRadialKernel_subset_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:53.846488+00:00
-- url     : https://prove2.me/theorems/6a785694-86d8-4756-b976-e52d3f72d3d9
-- title:
--   Ehrhart.WeightedTorusWeylRepresentativeBridge.support_productRadialKernel_subset_closedBall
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
open Ehrhart.WeightedTorusWeylRepresentativeBridge
open Set MeasureTheory Filter Complex
open scoped BigOperators ContDiff Convolution ENNReal Topology
open DolbeaultRegularity DolbeaultGraphDistributionBridge

theorem Ehrhart.WeightedTorusWeylRepresentativeBridge.support_productRadialKernel_subset_closedBall (n : ℕ) :
    Function.support (productRadialKernel (n := n)) ⊆
      Metric.closedBall
        (0 : TorusCharacters.LogSpace n) 1 := by sorry
