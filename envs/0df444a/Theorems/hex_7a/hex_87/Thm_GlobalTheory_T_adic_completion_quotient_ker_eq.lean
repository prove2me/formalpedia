-- Prove2me | Theorems.hex_7a.hex_87.Thm_GlobalTheory_T_adic_completion_quotient_ker_eq
-- name    : GlobalTheory.T.adic_completion_quotient_ker_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:44:35.559558+00:00
-- url     : https://prove2.me/theorems/7a8723c1-a1af-5ca1-b68c-b9b4224d37d0
-- title:
--   T: adic completion quotient ker eq
-- statement:
--   The T construction uses the adic completion quotient ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionQuotientKerEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdicCompletionQuotientKerEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEq
import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_34.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionQuotientKerEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adic_completion_quotient_ker_eq : ∀ (p : ℕ) (A : Type) [CommRing A], IsSMulRegular A (p : A) → Function.Surjective ((Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})).comp (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A))) ∧ RingHom.ker ((Ideal.Quotient.mk (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})).comp (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A))) = Ideal.span {(p : A)} := by sorry
