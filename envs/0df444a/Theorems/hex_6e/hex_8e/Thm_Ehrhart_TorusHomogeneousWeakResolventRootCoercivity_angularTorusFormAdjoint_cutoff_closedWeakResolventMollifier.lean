-- Prove2me | Theorems.hex_6e.hex_8e.Thm_Ehrhart_TorusHomogeneousWeakResolventRootCoercivity_angularTorusFormAdjoint_cutoff_closedWeakResolventMollifier
-- name    : Ehrhart.TorusHomogeneousWeakResolventRootCoercivity.angularTorusFormAdjoint_cutoff_closedWeakResolventMollifier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:06.698159+00:00
-- url     : https://prove2.me/theorems/6e8eed95-c1f4-47e4-9f81-f9121b2b153d
-- title:
--   Ehrhart.TorusHomogeneousWeakResolventRootCoercivity.angularTorusFormAdjoint_cutoff_closedWeakResolventMollifier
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

theorem Ehrhart.TorusHomogeneousWeakResolventRootCoercivity.angularTorusFormAdjoint_cutoff_closedWeakResolventMollifier
    {n : ℕ} {a : LogTorus n → ℝ}
    (ha : Continuous a)
    (ha3 : ContDiff ℝ 3 (angularCoverPotential a))
    (g : angularWeightedScalarL2 a)
    (ℓ m : ℕ) (q : LogTorus n) :
    let W : angularWeightedFormL2 a :=
      WithLp.snd
        (angularWeakDolbeaultResolvent a g :
          angularDolbeaultGraphAmbient a)
    angularTorusFormAdjoint a
      (cutoffPhysicalField m
        (angularGraphMollifiedPhysicalField W ℓ)) q =
      (sourceRadialCutoff m q : ℂ) *
        (-normalizedCoverMollification
          (complexTorusCoverLift
            (fun r : LogTorus n =>
              (g - angularWeakScalarResolventCLM a g) r))
          ℓ (sourceTorusCoverPoint q) +
          angularMollifiedPhysicalAdjointDriftCommutator
            W ℓ (sourceTorusCoverPoint q)) +
        angularSourceCutoffAdjointCommutator m
          (angularGraphMollifiedPhysicalField W ℓ) q := by sorry
