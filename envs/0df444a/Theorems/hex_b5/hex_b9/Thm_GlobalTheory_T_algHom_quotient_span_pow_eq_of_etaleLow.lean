-- Prove2me | Theorems.hex_b5.hex_b9.Thm_GlobalTheory_T_algHom_quotient_span_pow_eq_of_etaleLow
-- name    : GlobalTheory.T.algHom_quotient_span_pow_eq_of_etaleLow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:51.630147+00:00
-- url     : https://prove2.me/theorems/b5b90b97-4fe1-54ad-a43b-c3f119909b9a
-- title:
--   T: alg Hom quotient span pow eq of etale Low
-- statement:
--   The T construction uses the alg Hom quotient span pow eq of etale Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomQuotientSpanPowEqOfEtaleLowStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomQuotientSpanPowEqOfEtaleLowStatement.lean#L9-L15

import Mathlib
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomQuotientSpanPowEqOfEtaleLow
import Mathlib
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfullyFlatAdicCompletionSpan
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomQuotientSpanPowEqOfEtaleLowStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.algHom_quotient_span_pow_eq_of_etaleLow : ∀ (A R C : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
    [CommRing C] [Algebra R C] (ρ : R →+* A), ρ.comp (algebraMap A R) = RingHom.id A →
    ∀ t : R, RingHom.ker ρ = Ideal.span {t} → t ∈ nonZeroDivisors R →
    GlobalTheory.GoodEtale.EtaleLow A R C →
    ∀ (n : ℕ) (f f' : C →ₐ[R] R ⧸ Ideal.span {t} ^ n),
      (∀ c : C, f c - f' c ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {t} ^ n) t}) → f = f' := by sorry
