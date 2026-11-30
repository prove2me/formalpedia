-- Prove2me | Theorems.hex_c7.hex_3c.Thm_UpperTheory_GalS_split_tame
-- name    : UpperTheory.GalS.split_tame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:17.252131+00:00
-- url     : https://prove2.me/theorems/c73cb45b-7875-59da-81da-2976aaae1f7c
-- title:
--   Gal S: split tame
-- statement:
--   The Gal S construction uses the split tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SemisimpleOfFin.lean#L39-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/SemisimpleOfFin.lean#L39-L109

import Mathlib
import Definitions.hex_14.hex_d8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTame
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_f3.hex_bc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_SemisimpleOfFin
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne Module
open UpperTheory UpperTheory.GalS

theorem UpperTheory.GalS.split_tame {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [CharZero K] [IsAlgClosed K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K] {n t : ℕ} (I : Subgroup Γ) (Wd : Set Γ) (γ₀ : Γ) (h0 : γ₀ ∈ I)
    (hgen : (I : Set Γ) ⊆ closure ((Subgroup.closure (insert γ₀ Wd) : Subgroup Γ) : Set Γ))
    (ρ : Γ →* GL (Fin n) K) (hρ : Continuous fun g => (ρ g : Matrix (Fin n) (Fin n) K))
    (χ : Γ →* Kˣ) (hχ : Continuous fun g => (χ g : K)) (hfin : ∀ σ ∈ I, IsOfFinOrder (ρ σ))
    (hW : ∀ σ ∈ Wd, σ ∈ I ∧ (ρ σ : Matrix (Fin n) (Fin n) K).charpoly = (X - 1) ^ n ∧ χ σ = 1)
    (hm : (ρ γ₀ : Matrix (Fin n) (Fin n) K).charpoly.rootMultiplicity (χ γ₀ : K) = t) :
    ∃ U U' : Submodule K (Fin n → K), IsCompl U U' ∧ finrank K U' = t ∧ ∀ γ ∈ I,
      (∀ v ∈ U, (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ U) ∧
      ∀ v ∈ U', (ρ γ : Matrix (Fin n) (Fin n) K).mulVec v = (χ γ : K) • v := by sorry
