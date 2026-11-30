-- Prove2me | Theorems.hex_4b.hex_e4.Thm_Ehrhart_BergmanJetGlobalLogKernelEquiLipschitz_dense_finiteEnergySourceInteriorDifferentiability
-- name    : Ehrhart.BergmanJetGlobalLogKernelEquiLipschitz.dense_finiteEnergySourceInteriorDifferentiability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:12.329469+00:00
-- url     : https://prove2.me/theorems/4be481f2-3d5f-4be4-9e8e-7bf8600338f7
-- title:
--   Ehrhart.BergmanJetGlobalLogKernelEquiLipschitz.dense_finiteEnergySourceInteriorDifferentiability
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
open Ehrhart.BergmanJetGlobalLogKernelEquiLipschitz
open Set Function Filter MeasureTheory Metric
open SupportFunction LaplaceAsymptotics BergmanMonomials LatticeAsymptotics LaurentJetSeparatedness
open GlobalBergmanKernelBound MomentMinimizer MomentOptimizer MomentTargetGeodesic
open MomentFirstVariation MomentRegularity BergmanJetBasis MomentWeakGlobalKernel
open BergmanJetPointwiseLogKernel
open scoped BigOperators ENNReal NNReal Topology

theorem Ehrhart.BergmanJetGlobalLogKernelEquiLipschitz.dense_finiteEnergySourceInteriorDifferentiability
    {n : ℕ} (K : CenteredBody n)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K) :
    Dense
      {x : Space n |
        DifferentiableAt ℝ
            (F.potential : Space n → ℝ) x ∧
          SpatialBergmanFatouScheffe.actualGradient
            F.potential x ∈ interior K.carrier} := by sorry
