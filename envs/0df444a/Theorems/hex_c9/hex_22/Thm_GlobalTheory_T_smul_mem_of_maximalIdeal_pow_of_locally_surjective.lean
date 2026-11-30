-- Prove2me | Theorems.hex_c9.hex_22.Thm_GlobalTheory_T_smul_mem_of_maximalIdeal_pow_of_locally_surjective
-- name    : GlobalTheory.T.smul_mem_of_maximalIdeal_pow_of_locally_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:10.02154+00:00
-- url     : https://prove2.me/theorems/c9225e81-6861-52d4-aba9-70885f070abd
-- title:
--   T: smul mem of maximal Ideal pow of locally surjective
-- statement:
--   The T construction uses the smul mem of maximal Ideal pow of locally surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfMaximalIdealPowOfLocallySurjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfMaximalIdealPowOfLocallySurjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjective
import Mathlib
import Definitions.hex_9b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smul_mem_of_maximalIdeal_pow_of_locally_surjective : ∀ (R B : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup B] [Module R B] [Module.Finite R B] (N : Submodule R B), (∀ (p : Ideal R), p.IsPrime → p ≠ maximalIdeal R → ∀ b : B, ∃ t ∉ p, t • b ∈ N) → ∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, x • b ∈ N := by sorry
