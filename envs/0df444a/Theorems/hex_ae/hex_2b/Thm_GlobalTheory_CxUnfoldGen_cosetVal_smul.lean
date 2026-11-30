-- Prove2me | Theorems.hex_ae.hex_2b.Thm_GlobalTheory_CxUnfoldGen_cosetVal_smul
-- name    : GlobalTheory.CxUnfoldGen.cosetVal_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:03.537837+00:00
-- url     : https://prove2.me/theorems/ae2b101a-a91b-5c5e-9b6e-db832687fd05
-- title:
--   Cx Unfold Gen: coset Val smul
-- statement:
--   The Cx Unfold Gen construction uses the coset Val smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L150-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L150-L167

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
variable {Γ G₁ G₂ : Type} [Group Γ] [Group G₁] [Group G₂]
variable (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) {K₁ : Subgroup G₁} {K₂ : Subgroup G₂} (γ : G₁) (δ : G₂)
  {f₁ : G₁ → ℂ} {φ : G₂ → ℂ}

theorem GlobalTheory.CxUnfoldGen.cosetVal_smul (hf₁ : ∀ k ∈ K₁, ∀ g, f₁ (k⁻¹ * g * k) = f₁ g) (hφ : ∀ k ∈ K₂, ∀ g, φ (k⁻¹ * g * k) = φ g)
    (η : Γ) (h₁ : ι₁ η * γ = γ * ι₁ η) (h₂ : ι₂ η * δ = δ * ι₂ η) (u : LeftCosets (ι₁.prod ι₂) (K₁.prod K₂)) :
    cosetVal ι₁ ι₂ K₁ K₂ γ δ f₁ φ (η • u) = cosetVal ι₁ ι₂ K₁ K₂ γ δ f₁ φ u := by sorry
