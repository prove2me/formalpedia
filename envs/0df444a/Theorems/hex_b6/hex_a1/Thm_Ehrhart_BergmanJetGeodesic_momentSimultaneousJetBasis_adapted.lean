-- Prove2me | Theorems.hex_b6.hex_a1.Thm_Ehrhart_BergmanJetGeodesic_momentSimultaneousJetBasis_adapted
-- name    : Ehrhart.BergmanJetGeodesic.momentSimultaneousJetBasis_adapted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:46.631058+00:00
-- url     : https://prove2.me/theorems/b6a19344-313c-4cc9-9342-c6a6ca253661
-- title:
--   Ehrhart.BergmanJetGeodesic.momentSimultaneousJetBasis_adapted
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
open Ehrhart.BergmanJetGeodesic
open Set Function Filter MeasureTheory Module
open BergmanMonomials LatticeAsymptotics AdaptedBergmanBasis MomentOptimizer MomentFirstVariation
open MomentTargetGeodesic MomentRegularity BergmanJetBasis JetAdaptedOrthonormalBasis
open GenuineJetAdaptedBasisCounting
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace
  Topology

theorem Ehrhart.BergmanJetGeodesic.momentSimultaneousJetBasis_adapted
    {n k : ℕ} (K : CenteredBody n) (hk : 0 < k)
    (F : SourceFiniteEnergyPotential K)
    (htransport : finiteEnergySourceGradientPushforward F =
      normalizedTargetBodyMeasure K)
    (p : TorusCharacters.LogSpace n)
    (j : ℕ) (i : Fin (bergmanDimension K k)) :
    momentSimultaneousJetBasis K hk F htransport p i ∈
        momentJetFiltration K hk F htransport p j ∨
      momentSimultaneousJetBasis K hk F htransport p i ∈
        (momentJetFiltration K hk F htransport p j)ᗮ := by sorry
