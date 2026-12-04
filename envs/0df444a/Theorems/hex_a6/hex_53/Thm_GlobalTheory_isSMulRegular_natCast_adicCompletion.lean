-- Prove2me | Theorems.hex_a6.hex_53.Thm_GlobalTheory_isSMulRegular_natCast_adicCompletion
-- name    : GlobalTheory.isSMulRegular_natCast_adicCompletion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:40.54569+00:00
-- url     : https://prove2.me/theorems/a653724f-e033-5d31-b199-e844a1a7f537
-- title:
--   Global Theory: is SMul Regular nat Cast adic Completion
-- statement:
--   The Global Theory construction uses the is SMul Regular nat Cast adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularAdicCompletion.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularAdicCompletion.lean#L7-L40

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_bf.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
open GlobalTheory

theorem GlobalTheory.isSMulRegular_natCast_adicCompletion (p : ℕ) (A : Type) [CommRing A]
    (hp : IsSMulRegular A (p : A)) :
    IsSMulRegular (AdicCompletion (Ideal.span {(p : A)}) A)
      (p : AdicCompletion (Ideal.span {(p : A)}) A) := by sorry
