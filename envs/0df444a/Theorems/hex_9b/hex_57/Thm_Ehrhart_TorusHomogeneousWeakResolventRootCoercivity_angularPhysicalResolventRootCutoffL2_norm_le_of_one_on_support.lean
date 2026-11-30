-- Prove2me | Theorems.hex_9b.hex_57.Thm_Ehrhart_TorusHomogeneousWeakResolventRootCoercivity_angularPhysicalResolventRootCutoffL2_norm_le_of_one_on_support
-- name    : Ehrhart.TorusHomogeneousWeakResolventRootCoercivity.angularPhysicalResolventRootCutoffL2_norm_le_of_one_on_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:06.698159+00:00
-- url     : https://prove2.me/theorems/9b57617b-5e93-4aa3-b44b-a9d96005f244
-- title:
--   Ehrhart.TorusHomogeneousWeakResolventRootCoercivity.angularPhysicalResolventRootCutoffL2_norm_le_of_one_on_support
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
open Ehrhart.TorusHomogeneousWeakResolventRootCoercivity
open Set Function Filter MeasureTheory Matrix
open TorusCharacters WeightedTorusHilbert WeightedBrascampLieb WeightedResolventConstantCore
open JetEnvelopeRightDerivative EqualitySaturatingKillingPaths ComplexKillingSaturationBridge
open WeightedTorusDistributionBridge MatrixTorusBochnerCoreDensity
open MatrixTorusBochnerCoreApproximation MatrixTorusBochnerCoreConvergence WeightedTorusDolbeault
open WeightedTorusBochner WeightedTorusBrascampLieb MatrixTorusDolbeaultGraph TorusNoncompactBochner
open RadialPhysicalResolventRootCutoffPairing TorusWeakDolbeaultMollification TorusMollifiedBochner
open TorusWeightedAdjointMollification TorusFriedrichsCutoff TorusWeakRadialCutoffCommutator
open TorusWeakRadialExteriorEnergy TorusWeakRadialBochnerUpperBound
open TorusWeakRadialExteriorMollification TorusClosedMollifiedRootBochner
open TorusStrongWeightedCutoffAdjoint TorusWeakResolventRootBochner
open RadialPhysicalResolventRootCutoffUniformExtraction TorusHomogeneousSmoothRootBochner
open scoped BigOperators ENNReal ComplexConjugate InnerProductSpace
  MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology ContDiff

theorem Ehrhart.TorusHomogeneousWeakResolventRootCoercivity.angularPhysicalResolventRootCutoffL2_norm_le_of_one_on_support
    {n : ℕ} {a : LogTorus n → ℝ}
    (ha2 : ContDiff ℝ 2 (angularCoverPotential a))
    (hH : ∀ q : LogTorus n,
      (angularTorusComplexHessianMatrix a q).PosDef)
    (W : angularWeightedFormL2 a)
    (m M : ℕ)
    (hone : ∀ q ∈ tsupport (sourceRadialCutoff (n := n) m),
      sourceRadialCutoff M q = 1) :
    ‖angularPhysicalResolventRootCutoffL2 ha2 hH W m‖ ≤
      ‖angularPhysicalResolventRootCutoffL2 ha2 hH W M‖ := by sorry
