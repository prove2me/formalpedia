-- Prove2me | Theorems.hex_74.hex_5a.Thm_GlobalTheory_GoodEtaleSection_algHom_quot_eq_of_etaleLow
-- name    : GlobalTheory.GoodEtaleSection.algHom_quot_eq_of_etaleLow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:00.044889+00:00
-- url     : https://prove2.me/theorems/745ad18b-142c-5299-be7c-6b1c781cf243
-- title:
--   Good Etale Section: alg Hom quot eq of etale Low
-- statement:
--   The Good Etale Section construction uses the alg Hom quot eq of etale Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomQuotientSpanPowEqOfEtaleLow.lean#L9-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomQuotientSpanPowEqOfEtaleLow.lean#L9-L93

import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfullyFlatAdicCompletionSpan
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomQuotientSpanPowEqOfEtaleLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.GoodEtaleSection

theorem GlobalTheory.GoodEtaleSection.algHom_quot_eq_of_etaleLow : ∀ (A R C : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [CommRing C] [Algebra R C] (ρ : R →+* A), ρ.comp (algebraMap A R) = RingHom.id A →
    ∀ t : R, RingHom.ker ρ = Ideal.span {t} → t ∈ nonZeroDivisors R →
    GlobalTheory.GoodEtale.EtaleLow A R C →
    ∀ (n : ℕ) (f f' : C →ₐ[R] R ⧸ Ideal.span {t} ^ n),
      (∀ c : C, f c - f' c ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {t} ^ n) t}) → f = f' := by sorry
