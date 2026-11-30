-- Prove2me | Theorems.hex_51.hex_fe.Thm_GlobalTheory_CxUnfoldGen_pointSum_centralizer_eq
-- name    : GlobalTheory.CxUnfoldGen.pointSum_centralizer_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:47.512257+00:00
-- url     : https://prove2.me/theorems/51fed3bf-0205-503b-abb3-d5a4b5fc6b05
-- title:
--   Cx Unfold Gen: point Sum centralizer eq
-- statement:
--   The Cx Unfold Gen construction uses the point Sum centralizer eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L169-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean#L169-L207

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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

theorem GlobalTheory.CxUnfoldGen.pointSum_centralizer_eq (hf₁ : ∀ k ∈ K₁, ∀ g, f₁ (k⁻¹ * g * k) = f₁ g)
    (hφ : ∀ k ∈ K₂, ∀ g, φ (k⁻¹ * g * k) = φ g) (y₀ : Γ) :
    pointSum (ι₁.comp (Subgroup.centralizer {y₀}).subtype) (ι₂.comp (Subgroup.centralizer {y₀}).subtype)
        (MonoidHom.id G₂) K₁ K₂ (ι₁ y₀) (ι₂ y₀) f₁ φ =
      ∑ᶠ o : MulAction.orbitRel.Quotient (Subgroup.centralizer {y₀}) (LeftCosets (ι₁.prod ι₂) (K₁.prod K₂)),
        ((Nat.card (MulAction.stabilizer Γ (Quotient.out o) ⊓ Subgroup.centralizer {y₀} : Subgroup Γ) : ℕ) : ℂ)⁻¹ *
          cosetVal ι₁ ι₂ K₁ K₂ (ι₁ y₀) (ι₂ y₀) f₁ φ (Quotient.out o) := by sorry
