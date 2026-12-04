-- Prove2me | Theorems.hex_60.hex_6c.Thm_GlobalTheory_OneForm_image_le_of_type
-- name    : GlobalTheory.OneForm.image_le_of_type
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:14.03149+00:00
-- url     : https://prove2.me/theorems/606cdc07-0cbd-52bc-99fa-a7f1a8e143ac
-- title:
--   One Form: image le of type
-- statement:
--   The One Form construction uses the image le of type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L127-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneVectorOfMultiplicityOne.lean#L127-L172

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_bc.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalInducedCharacter
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalIdempotentCharacters
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneForm
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
  {V : Type} [AddCommGroup V] [Module K V]

theorem GlobalTheory.OneForm.image_le_of_type {V₀ : Type} [AddCommGroup V₀] [Module K V₀] {σ : K →+* ℂ} {E : Type} [AddCommGroup E] [Module ℂ E]
    (r : Representation K G V) (r₀ : Representation K G V₀) (ρ : Representation ℂ G E)
    (ι : V →ₛₗ[σ] E) (ι₀ : V₀ →ₛₗ[σ] E) (hι : ∀ g x, ι (r g x) = ρ g (ι x)) (hι₀ : ∀ g x, ι₀ (r₀ g x) = ρ g (ι₀ x))
    (Z : Submodule K V) (Z₀ : Submodule K V₀) (hZ : ∀ g, ∀ x ∈ Z, r g x ∈ Z) (hZ₀ : ∀ g, ∀ x ∈ Z₀, r₀ g x ∈ Z₀)
    (X : Finset (G → K)) (hX : ∀ χ ∈ X, IsAbsIrrChar χ) (P : Subgroup G) (ψ : P →* Kˣ)
    (hgen : ∀ χ ∈ X, typeSum P ψ χ ≠ 0)
    (h0 : ∀ y ∈ Z ⊓ LinearMap.range (r.asAlgebraHom (goodAt X P ψ)), ∃ y₀ ∈ Z₀, ι₀ y₀ = ι y)
    (P' : Subgroup G) (ψ' : P' →* Kˣ) :
    ∀ x ∈ Z ⊓ LinearMap.range (r.asAlgebraHom (goodAt X P' ψ')),
      ∃ x₀ ∈ Z₀ ⊓ LinearMap.range (r₀.asAlgebraHom (goodAt X P' ψ')), ι₀ x₀ = ι x := by sorry
