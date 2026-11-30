-- Prove2me | Theorems.hex_53.hex_74.Thm_GlobalTheory_AbsIntClosedLocal_exists_root_sub_mem_of_eval_mem
-- name    : GlobalTheory.AbsIntClosedLocal.exists_root_sub_mem_of_eval_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:52:54.903963+00:00
-- url     : https://prove2.me/theorems/53744bce-525a-506a-b31b-f218732f4787
-- title:
--   Abs Int Closed Local: exists root sub mem of eval mem
-- statement:
--   The Abs Int Closed Local construction uses the exists root sub mem of eval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootSubMemOfEvalMem.lean#L6-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootSubMemOfEvalMem.lean#L6-L43

import Mathlib
import Definitions.hex_73.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootSubMemOfEvalMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.AbsIntClosedLocal

theorem GlobalTheory.AbsIntClosedLocal.exists_root_sub_mem_of_eval_mem (T : Type) [CommRing T] [IsLocalRing T] [IsDomain T]
    (hroot : ∀ f : Polynomial T, f.Monic → 0 < f.natDegree → ∃ x : T, f.eval x = 0) :
    ∀ (n : ℕ) (f : T[X]), f.Monic → f.natDegree = n → ∀ a₀ : T, f.eval a₀ ∈ maximalIdeal T →
      ∃ a : T, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal T := by sorry
