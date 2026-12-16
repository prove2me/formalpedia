-- Prove2me | Theorems.hex_52.hex_c8.Thm_GlobalTheory_AdelicLimitCompactness_eval_ofInt
-- name    : GlobalTheory.AdelicLimitCompactness.eval_ofInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:57.857606+00:00
-- url     : https://prove2.me/theorems/52c8ab6d-b8a2-5dfa-b59c-b943d1372c1a
-- title:
--   Adelic Limit Compactness: eval of Int
-- statement:
--   The Adelic Limit Compactness construction uses the eval of Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSpaceIntegers.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSpaceIntegers.lean#L50-L51

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}

theorem GlobalTheory.AdelicLimitCompactness.eval_ofInt (x : ∀ v : AwayP p, v.1.adicCompletionIntegers ℚ) (v : AwayP p) :
    AfP.eval v (ofInt x) = x v := by sorry
