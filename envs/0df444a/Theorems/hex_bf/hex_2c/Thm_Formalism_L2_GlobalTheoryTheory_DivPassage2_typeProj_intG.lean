-- Prove2me | Theorems.hex_bf.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_intG
-- name    : Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_intG
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:42.588215+00:00
-- url     : https://prove2.me/theorems/bf2cc26a-89d6-5354-84cf-1ac8c968c5b4
-- title:
--   Div Passage2: type Proj int G
-- statement:
--   The Div Passage2 construction uses the type Proj int G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/PassageBaseSymmetricLevels.lean#L125-L133

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
variable [NumberField K]

theorem Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_intG [Fintype Γ] (ρ : Γ →* Matrix (Fin n) (Fin n) K) (H : Subgroup Γ) (χ : H →* Kˣ)
    (R : Submodule (𝓞 K) (Fin n → K)) (hR : ∀ g, ∀ x ∈ R, ρ g *ᵥ x ∈ R) :
    ∀ x ∈ R, ((Fintype.card Γ : ℕ) : 𝓞 K) • (typeProj ρ H χ *ᵥ x) ∈ R := by sorry
