-- Prove2me | Theorems.hex_a8.hex_8f.Thm_GlobalTheory_modDepthGE_two_of_isSMulRegular_of_quotSMulTop
-- name    : GlobalTheory.modDepthGE_two_of_isSMulRegular_of_quotSMulTop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:59.766179+00:00
-- url     : https://prove2.me/theorems/a88f55c1-09c9-4e2f-8b38-c0dbb44d437e
-- title:
--   Global Theory: mod Depth GE two of is SMul Regular of quot SMul Top
-- statement:
--   The Global Theory construction uses the mod Depth GE two of is SMul Regular of quot SMul Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfRegularQuotientNoSocle.lean#L7-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfRegularQuotientNoSocle.lean#L7-L49

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_7b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfRegularQuotientNoSocle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
open GlobalTheory

theorem GlobalTheory.modDepthGE_two_of_isSMulRegular_of_quotSMulTop :
    ∀ (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (M : Type) [AddCommGroup M]
      [Module S M] [Module.Finite S M] [Nontrivial M] (x : S), x ∈ maximalIdeal S →
      IsSMulRegular M x →
      (∀ u : M, (∀ a ∈ maximalIdeal S, a • u ∈ x • (⊤ : Submodule S M)) →
        u ∈ x • (⊤ : Submodule S M)) →
      ReciprocityTheory.CA.ModDepthGE S M 2 := by sorry
