-- Prove2me | Theorems.hex_b0.hex_27.Thm_GlobalTheory_T_modDepthGE_two_of_regular_quotient_no_socle
-- name    : GlobalTheory.T.modDepthGE_two_of_regular_quotient_no_socle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:00.75927+00:00
-- url     : https://prove2.me/theorems/b027ed5d-0fa0-4842-8e81-fb4c3bf5ee8b
-- title:
--   T: mod Depth GE two of regular quotient no socle
-- statement:
--   The T construction uses the mod Depth GE two of regular quotient no socle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfRegularQuotientNoSocleStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfRegularQuotientNoSocleStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfRegularQuotientNoSocle
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_da.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfRegularQuotientNoSocleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.modDepthGE_two_of_regular_quotient_no_socle : ∀ (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] [Nontrivial M] (x : S), x ∈ maximalIdeal S → IsSMulRegular M x → (∀ u : M, (∀ a ∈ maximalIdeal S, a • u ∈ x • (⊤ : Submodule S M)) → u ∈ x • (⊤ : Submodule S M)) → ReciprocityTheory.CA.ModDepthGE S M 2 := by sorry
