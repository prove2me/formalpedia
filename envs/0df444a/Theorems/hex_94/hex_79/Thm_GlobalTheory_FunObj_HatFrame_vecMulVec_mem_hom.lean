-- Prove2me | Theorems.hex_94.hex_79.Thm_GlobalTheory_FunObj_HatFrame_vecMulVec_mem_hom
-- name    : GlobalTheory.FunObj.HatFrame.vecMulVec_mem_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:28:42.817704+00:00
-- url     : https://prove2.me/theorems/9479bb1a-04b2-43bd-95ed-6f9bc0da1fc1
-- title:
--   Hat Frame: vec Mul Vec mem hom
-- statement:
--   The Hat Frame construction uses the vec Mul Vec mem hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L145-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L145-L164

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.DIV GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => Formalism.L2.Herm.intAf F E
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)

theorem GlobalTheory.FunObj.HatFrame.vecMulVec_mem_hom {Λ : Submodule (𝓞 E) (Fin n → E)} {Λ' : Submodule (𝓞 E) (Fin m → E)}
    {β : GL (Fin n) 𝒜} (hβ : IsFrame β Λ) {l' : Fin m → E} (hl' : l' ∈ Λ') {l : Fin n → E}
    (hl : ∀ k, ((β : Matrix (Fin n) (Fin n) 𝒜)ᵀ *ᵥ fun j => ι (l j)) k ∈ 𝒮) :
    ∀ y ∈ Λ, vecMulVec l' l *ᵥ y ∈ Λ' := by sorry
