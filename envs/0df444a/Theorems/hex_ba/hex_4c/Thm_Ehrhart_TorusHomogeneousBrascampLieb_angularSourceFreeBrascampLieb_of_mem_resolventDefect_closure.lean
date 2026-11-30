-- Prove2me | Theorems.hex_ba.hex_4c.Thm_Ehrhart_TorusHomogeneousBrascampLieb_angularSourceFreeBrascampLieb_of_mem_resolventDefect_closure
-- name    : Ehrhart.TorusHomogeneousBrascampLieb.angularSourceFreeBrascampLieb_of_mem_resolventDefect_closure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:08.235634+00:00
-- url     : https://prove2.me/theorems/ba4c442d-ae1f-4188-9f67-07c89d1f9a1b
-- title:
--   Ehrhart.TorusHomogeneousBrascampLieb.angularSourceFreeBrascampLieb_of_mem_resolventDefect_closure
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
open Ehrhart.TorusHomogeneousBrascampLieb
open Set Function Filter MeasureTheory Matrix
open TorusCharacters WeightedTorusHilbert WeightedBrascampLieb WeightedResolventConstantCore
open EqualitySaturatingKillingPaths ComplexKillingSaturationBridge WeightedDolbeaultBochnerIdentity
open MatrixTorusBochnerIdentity MatrixTorusBochnerCoreDensity MatrixTorusBochnerCoreApproximation
open MatrixTorusBochnerCoreConvergence WeightedTorusDolbeault WeightedTorusBrascampLieb
open MatrixTorusDolbeaultGraph TorusDeckGraphAdjoint TorusFriedrichsCutoff
open RadialPhysicalVelocityCompactGraph RadialPhysicalInverseSquareRootEnergy
open RadialPhysicalResolventRootCutoffPairing RadialPhysicalResolventDefectReduction
open TorusHomogeneousWeakResolventRootCoercivity
open scoped BigOperators ENNReal ComplexConjugate ComplexOrder
  MatrixOrder InnerProductSpace Topology ContDiff

theorem Ehrhart.TorusHomogeneousBrascampLieb.angularSourceFreeBrascampLieb_of_mem_resolventDefect_closure
    {n : ℕ} {a : LogTorus n → ℝ} (ha : Continuous a)
    (ha3 : ContDiff ℝ 3 (angularCoverPotential a))
    (hH : ∀ q : LogTorus n,
      (angularTorusComplexHessianMatrix a q).PosDef)
    {U : LogSpace n → ℂ} (hU : ContDiff ℝ 3 U)
    (hperiod : ∀ d : Fin n → ℤ, Function.Periodic U (imaginaryShift d))
    (hu : MemLp (torusScalarRepresentative U) 2
      (angularWeightedTorusMeasure a))
    (hr : MemLp (angularSourceFreeInverseRootGradientField a U)
      2 (angularWeightedTorusMeasure a))
    (hclosure :
      hu.toLp (torusScalarRepresentative U) ∈
        ((ContinuousLinearMap.id ℂ (angularWeightedScalarL2 a) -
          angularWeakScalarResolventCLM a).range).topologicalClosure) :
    ‖hu.toLp (torusScalarRepresentative U)‖ ≤
      ‖angularSourceFreeInverseRootGradientL2 hr‖ := by sorry
