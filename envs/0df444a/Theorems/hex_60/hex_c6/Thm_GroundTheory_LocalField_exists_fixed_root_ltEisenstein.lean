-- Prove2me | Theorems.hex_60.hex_c6.Thm_GroundTheory_LocalField_exists_fixed_root_ltEisenstein
-- name    : GroundTheory.LocalField.exists_fixed_root_ltEisenstein
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:01:50.958159+00:00
-- url     : https://prove2.me/theorems/60c68e1c-8aa3-562c-a12e-c9fcd4109009
-- title:
--   Local Field: exists fixed root lt Eisenstein
-- statement:
--   The Local Field construction uses the exists fixed root lt Eisenstein property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L325-L509
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L325-L509

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω] [IsSepClosed Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) (u : 𝒪[K]ˣ) (m : ℕ)
set_option maxHeartbeats 1000000
include hπ

theorem GroundTheory.LocalField.exists_fixed_root_ltEisenstein (σ : Ω ≃ₐ[K] Ω)
    (hσ : unramifiedDegree K Ω σ = Multiplicative.ofAdd 1) {l : Ω}
    (hl : Polynomial.aeval l ((ltEisenstein π m).map (algebraMap 𝒪[K] K)) = 0)
    (hσl : σ l = psEval (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π)
      ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K])).toPowerSeries fun _ => l) :
    ∃ x : Ω, Polynomial.aeval x ((ltEisenstein ((u : 𝒪[K]) * π) m).map (algebraMap 𝒪[K] K)) = 0 ∧
      σ x = x ∧ ∀ τ : Ω ≃ₐ[K] Ω, (∀ y ∈ maximalUnramifiedExtension K Ω, τ y = y) → τ l = l →
        τ x = x := by sorry
