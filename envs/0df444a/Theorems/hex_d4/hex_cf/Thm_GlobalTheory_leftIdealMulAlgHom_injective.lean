-- Prove2me | Theorems.hex_d4.hex_cf.Thm_GlobalTheory_leftIdealMulAlgHom_injective
-- name    : GlobalTheory.leftIdealMulAlgHom_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:35.971629+00:00
-- url     : https://prove2.me/theorems/d4cf7518-a9cf-5b3e-912f-a728b1f2b39d
-- title:
--   Global Theory: left Ideal Mul Alg Hom injective
-- statement:
--   The Global Theory construction uses the left Ideal Mul Alg Hom injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaAlgEquivMatrixOfIdempotent.lean#L25-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AzumayaAlgEquivMatrixOfIdempotent.lean#L25-L39

import Mathlib
import Definitions.hex_6e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AzumayaAlgEquivMatrixOfIdempotent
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
open GlobalTheory
variable {A : Type} [CommRing A] {Λ : Type} [Ring Λ] [Algebra A Λ]

theorem GlobalTheory.leftIdealMulAlgHom_injective (e : Λ)
    (h : ∃ (N : ℕ) (a b : Fin N → Λ), ∑ i, a i * e * b i = 1) :
    Function.Injective (leftIdealMulAlgHom A e) := by sorry
