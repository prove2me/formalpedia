-- Prove2me | Theorems.hex_cb.hex_b9.Thm_Ehrhart_WeightedTorusGraphWeakBridge_weightedFormGraphGenerator_complexCoverLift_ae_eq
-- name    : Ehrhart.WeightedTorusGraphWeakBridge.weightedFormGraphGenerator_complexCoverLift_ae_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:52.714743+00:00
-- url     : https://prove2.me/theorems/cbb9e2e7-1d16-4439-9986-448360f73d26
-- title:
--   Ehrhart.WeightedTorusGraphWeakBridge.weightedFormGraphGenerator_complexCoverLift_ae_eq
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
open Ehrhart.WeightedTorusGraphWeakBridge
open Set Function MeasureTheory Filter
open EqualitySaturatingKillingPaths ComplexKillingSaturationBridge DolbeaultGraphDistributionBridge
open WeightedTorusDistributionBridge
open scoped BigOperators ENNReal InnerProductSpace Topology Convolution

theorem Ehrhart.WeightedTorusGraphWeakBridge.weightedFormGraphGenerator_complexCoverLift_ae_eq
    {n k : ℕ} {φ : Space n → ℝ}
    (hφ : Continuous φ)
    (F : TorusCharacters.LogSpace n → ℂ)
    (hperiod : ∀ q : Fin n → ℤ,
      Function.Periodic F (TorusCharacters.imaginaryShift q))
    (hD : MemLp (torusFunctionBarPartialRepresentative F) 2
      (WeightedTorusHilbert.weightedTorusMeasure k φ))
    (j : Fin n) :
    complexTorusCoverLift
      (fun z : WeightedTorusHilbert.LogTorus n =>
        (torusFunctionBarPartialL2 φ F hD z :
          EuclideanSpace ℂ (Fin n)) j) =ᵐ[
            (volume : Measure (TorusCharacters.LogSpace n))]
      (fun z => barPartialCoordinate F z j) := by sorry
