-- Prove2me | Theorems.hex_78.hex_dd.Thm_Ehrhart_WeightedTorusBochner_angular_partitioned_coverWeighted_integral_eq_torus
-- name    : Ehrhart.WeightedTorusBochner.angular_partitioned_coverWeighted_integral_eq_torus
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:57.23131+00:00
-- url     : https://prove2.me/theorems/78ddc5da-8287-47b4-b663-166852614409
-- title:
--   Ehrhart.WeightedTorusBochner.angular_partitioned_coverWeighted_integral_eq_torus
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
open Ehrhart.WeightedTorusBochner
open Set Function MeasureTheory Filter Matrix
open WeightedTorusHilbert JetEnvelopeSlopeConvergence EqualitySaturatingKillingPaths
open ComplexKillingSaturationBridge WeightedDolbeaultBochnerIdentity WeightedTorusDistributionBridge
open WeightedTorusGraphWeakBridge MatrixTorusBochnerBridge MatrixTorusBochnerIdentity
open WeightedTorusDolbeault
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  Topology ContDiff

theorem Ehrhart.WeightedTorusBochner.angular_partitioned_coverWeighted_integral_eq_torus
    {n : ℕ} {a : LogTorus n → ℝ} (ha : Continuous a)
    {f : LogTorus n → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    logarithmicCoverJacobianFactor n •
      (∫ z : TorusCharacters.LogSpace n,
        (coverAngularSmoothPartition z : ℂ) *
          f (complexTorusCoverProjection n z)
        ∂(coverWeightedMeasure (angularCoverPotential a))) =
      ∫ p : LogTorus n, f p ∂(angularWeightedTorusMeasure a) := by sorry
