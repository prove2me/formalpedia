-- Prove2me | Theorems.hex_b6.hex_07.Thm_GlobalTheory_exists_not_mem_ker_smul_mem_map_of_one_tmul_eq_zero
-- name    : GlobalTheory.exists_not_mem_ker_smul_mem_map_of_one_tmul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:53.283641+00:00
-- url     : https://prove2.me/theorems/b6075a5b-47aa-4535-8a94-3b2aa9cd5e6b
-- title:
--   Global Theory: exists not mem ker smul mem map of one tmul eq zero
-- statement:
--   The Global Theory construction uses the exists not mem ker smul mem map of one tmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalSequenceContinuityAll.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalSequenceContinuityAll.lean#L23-L47

import Mathlib
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Polynomial
open GlobalTheory

theorem GlobalTheory.exists_not_mem_ker_smul_mem_map_of_one_tmul_eq_zero (A B K : Type) [CommRing A] [CommRing B]
    [Algebra A B] [Field K] [Algebra A K] (b : B) (h : (1 : K) ⊗ₜ[A] b = 0) :
    ∃ f : A, f ∉ RingHom.ker (algebraMap A K) ∧
      f • b ∈ (RingHom.ker (algebraMap A K)).map (algebraMap A B) := by sorry
