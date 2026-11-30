-- Prove2me | Theorems.hex_b7.hex_3b.Thm_P2M_GlobalTheory_T_injective_and_saturated_of_injective_mod_regular__bd87414d1004
-- name    : P2M_GlobalTheory_T_injective_and_saturated_of_injective_mod_regular__bd87414d1004
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:56:08.509345+00:00
-- url     : https://prove2.me/theorems/b73bae02-3ce8-468f-9881-f498403b1ca1
-- title:
--   P2 M Global Theory T injective and saturated of injective mod regular  bd87414d1004: P2 M Global Theory T injective and saturated of injective mod regular  bd87414d1004
-- statement:
--   The P2 M Global Theory T injective and saturated of injective mod regular  bd87414d1004 construction uses the P2 M Global Theory T injective and saturated of injective mod regular  bd87414d1004 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveAndSaturatedOfInjectiveModRegularStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveAndSaturatedOfInjectiveModRegularStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveAndSaturatedOfInjectiveModRegular
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveAndSaturatedOfInjectiveModRegularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_injective_and_saturated_of_injective_mod_regular__bd87414d1004 : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (A B : Type) [CommRing A] [Algebra R A] [Module.Finite R A] [CommRing B] [Algebra R B] (f : R), f ∈ maximalIdeal R → IsSMulRegular B f → ∀ ψ : A →ₐ[R] B, (∀ a : A, ψ a ∈ (Ideal.span {f}).map (algebraMap R B) → a ∈ (Ideal.span {f}).map (algebraMap R A)) → Function.Injective ψ ∧ ∀ b : B, f • b ∈ ψ.range → b ∈ ψ.range := by sorry

alias «GlobalTheory».«T».«injective_and_saturated_of_injective_mod_regular'» := P2M_GlobalTheory_T_injective_and_saturated_of_injective_mod_regular__bd87414d1004
