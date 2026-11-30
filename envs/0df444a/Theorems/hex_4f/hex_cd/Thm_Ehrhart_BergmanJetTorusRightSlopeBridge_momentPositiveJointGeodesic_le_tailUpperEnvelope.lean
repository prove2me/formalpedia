-- Prove2me | Theorems.hex_4f.hex_cd.Thm_Ehrhart_BergmanJetTorusRightSlopeBridge_momentPositiveJointGeodesic_le_tailUpperEnvelope
-- name    : Ehrhart.BergmanJetTorusRightSlopeBridge.momentPositiveJointGeodesic_le_tailUpperEnvelope
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:06.698159+00:00
-- url     : https://prove2.me/theorems/4fcdb4de-c971-45e9-a42c-d118d2cb1bb0
-- title:
--   Ehrhart.BergmanJetTorusRightSlopeBridge.momentPositiveJointGeodesic_le_tailUpperEnvelope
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
open Ehrhart.BergmanJetTorusRightSlopeBridge
open Set Function Filter MeasureTheory Metric
open TorusCharacters WeightedTorusHilbert SupportFunction LaplaceAsymptotics BergmanMonomials
open BergmanGeodesicConvexity JetEnvelopeRightDerivative ActualJetUpperEnvelope MomentOptimizer
open MomentTargetGeodesic MomentFirstVariation MomentRegularity MomentWeakGlobalKernel
open BergmanJetGeodesic BergmanJetProfileBridge BergmanJetRealGeodesic BergmanJetUpperEnvelope
open BergmanJetEnvelopeLimit BergmanJetTorusEnvelope BergmanJetTorusSlopeBridge
open BergmanJetPointwiseLogKernel
open scoped BigOperators ENNReal InnerProductSpace Topology

theorem Ehrhart.BergmanJetTorusRightSlopeBridge.momentPositiveJointGeodesic_le_tailUpperEnvelope
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : LogSpace n) (r k : ℕ)
    (hk : momentJointTailStart K F htransport p + r ≤ k)
    (w : PositiveJointLogSpace n) :
    momentPositiveJointGeodesic K F htransport p k w ≤
      momentJointTailUpperEnvelope K F htransport p r w := by sorry
