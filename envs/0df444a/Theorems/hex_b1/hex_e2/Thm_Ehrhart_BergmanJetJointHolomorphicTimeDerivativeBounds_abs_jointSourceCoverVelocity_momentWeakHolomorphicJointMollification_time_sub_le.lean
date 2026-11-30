-- Prove2me | Theorems.hex_b1.hex_e2.Thm_Ehrhart_BergmanJetJointHolomorphicTimeDerivativeBounds_abs_jointSourceCoverVelocity_momentWeakHolomorphicJointMollification_time_sub_le
-- name    : Ehrhart.BergmanJetJointHolomorphicTimeDerivativeBounds.abs_jointSourceCoverVelocity_momentWeakHolomorphicJointMollification_time_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:08.235634+00:00
-- url     : https://prove2.me/theorems/b1e2eb1e-4c04-4cc4-90c5-730a99cd0638
-- title:
--   Ehrhart.BergmanJetJointHolomorphicTimeDerivativeBounds.abs_jointSourceCoverVelocity_momentWeakHolomorphicJointMollification_time_sub_le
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
open Ehrhart.BergmanJetJointHolomorphicTimeDerivativeBounds
open Set Function Filter MeasureTheory Metric
open TorusCharacters WeightedTorusHilbert MatrixTorusBochnerBridge MomentOptimizer
open MomentTargetGeodesic MomentFirstVariation BergmanJetEnvelopePlurisubharmonic
open BergmanJetUpperEnvelope BergmanJetStrictRadialRegularizer BergmanJetJointHolomorphicClosure
open BergmanJetJointHolomorphicPlurisubharmonicSmoothing BergmanJetJointHolomorphicStrictSchur
open ActualJetUpperEnvelope JetEnvelopeGlobalPlurisubharmonic JetEnvelopeRightDerivative
open JetEnvelopeTrueRadialMollifier EnvelopeSmoothing EnvelopeGeneralTorusDescent
open RadialAccelerationBounds
open scoped BigOperators ENNReal Topology ContDiff Convolution
  ComplexConjugate ComplexOrder
attribute [local instance] Ehrhart.BergmanJetJointHolomorphicTimeDerivativeBounds.sourceJointCoverVolume_isAddHaar

theorem Ehrhart.BergmanJetJointHolomorphicTimeDerivativeBounds.abs_jointSourceCoverVelocity_momentWeakHolomorphicJointMollification_time_sub_le
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p z : LogSpace n) (k : ℕ) (s t : ℝ) :
    |jointSourceCoverVelocity
        (momentWeakHolomorphicJointTrueRadialMollification
          K F htransport p k)
          (sourceJointTimeEmbedding z t) -
      jointSourceCoverVelocity
        (momentWeakHolomorphicJointTrueRadialMollification
          K F htransport p k)
          (sourceJointTimeEmbedding z s)| ≤
      BodyScale.canonicalScale K *
        sourceJointTrueRadialTimeKernelMass n k * |t - s| := by sorry
