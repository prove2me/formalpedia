-- Prove2me | Theorems.hex_6a.hex_8b.Thm_GlobalTheory_FunObj_HatFrame_gen_mem_frGrp
-- name    : GlobalTheory.FunObj.HatFrame.gen_mem_frGrp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:24:58.393633+00:00
-- url     : https://prove2.me/theorems/6a8b5c61-2bf3-584b-848b-6ca8526708e8
-- title:
--   Hat Frame: gen mem fr Grp
-- statement:
--   The Hat Frame construction uses the gen mem fr Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L115-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemHatMxHomLatIff.lean#L115-L126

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

theorem GlobalTheory.FunObj.HatFrame.gen_mem_frGrp {Λ : Submodule (𝓞 E) (Fin n → E)} {Λ' : Submodule (𝓞 E) (Fin m → E)}
    {β : GL (Fin n) 𝒜} {β' : GL (Fin m) 𝒜} (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ') {𝔪 : Ideal (𝓞 E)}
    {α : FiniteAdeleRing (𝓞 F) F} (hα : α ∈ intAd F) {a : 𝓞 E} (ha : a ∈ 𝔪) {x : Matrix (Fin m) (Fin n) E}
    (hx : ∀ y ∈ Λ, x *ᵥ y ∈ Λ') :
    (Matrix.of fun i j => (a • x) i j ⊗ₜ[F] α : Matrix (Fin m) (Fin n) 𝒜) ∈ frGrp β β' (idS F 𝔪) := by sorry
