-- Prove2me | Theorems.hex_69.hex_5c.Thm_Ehrhart_WeightedTorusClosedGraphWeakBridge_coverTestWithinFundamentalCell_of_tsupport_subset_interior
-- name    : Ehrhart.WeightedTorusClosedGraphWeakBridge.coverTestWithinFundamentalCell_of_tsupport_subset_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:52.714743+00:00
-- url     : https://prove2.me/theorems/695c559c-15fd-462f-be25-86c79c2a65f6
-- title:
--   Ehrhart.WeightedTorusClosedGraphWeakBridge.coverTestWithinFundamentalCell_of_tsupport_subset_interior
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
open Ehrhart.WeightedTorusClosedGraphWeakBridge
open Set Function MeasureTheory Filter
open WeightedTorusHilbert WeightedBrascampSaturation ComplexKillingSaturationBridge
open DolbeaultGraphDistributionBridge WeightedTorusDistributionBridge WeightedTorusGraphWeakBridge
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution
  Manifold ContDiff

theorem Ehrhart.WeightedTorusClosedGraphWeakBridge.coverTestWithinFundamentalCell_of_tsupport_subset_interior
    {n : ℕ} (b : Space n)
    {ψ : TorusCharacters.LogSpace n → ℝ}
    (hψ : tsupport ψ ⊆ coverFundamentalInterior b) :
    tsupport ψ ⊆ coverFundamentalCell b := by sorry
