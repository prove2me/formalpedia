-- Prove2me | Theorems.hex_93.hex_95.Thm_GlobalTheory_smul_mem_of_maximalIdeal_pow_of_locally_eq
-- name    : GlobalTheory.smul_mem_of_maximalIdeal_pow_of_locally_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:04.524596+00:00
-- url     : https://prove2.me/theorems/9395cacf-b231-5270-a0b6-bf0d0482a93f
-- title:
--   Global Theory: smul mem of maximal Ideal pow of locally eq
-- statement:
--   The Global Theory construction uses the smul mem of maximal Ideal pow of locally eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfMaximalIdealPowOfLocallySurjective.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulMemOfMaximalIdealPowOfLocallySurjective.lean#L6-L48

import Mathlib
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfMaximalIdealPowOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.smul_mem_of_maximalIdeal_pow_of_locally_eq :
    ∀ (R B : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup B] [Module R B]
      [Module.Finite R B] (N : Submodule R B),
      (∀ (p : Ideal R), p.IsPrime → p ≠ maximalIdeal R → ∀ b : B, ∃ t ∉ p, t • b ∈ N) →
      ∃ k : ℕ, ∀ x ∈ maximalIdeal R ^ k, ∀ b : B, x • b ∈ N := by sorry
