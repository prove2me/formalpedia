-- Prove2me | Theorems.hex_b8.hex_86.Thm_GlobalTheory_NilpExpLog_exp_truncLog_one_add
-- name    : GlobalTheory.NilpExpLog.exp_truncLog_one_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:48:46.062149+00:00
-- url     : https://prove2.me/theorems/b8865caf-9adc-5c81-ac2f-c2ab8e5b380b
-- title:
--   Nilp Exp Log: exp trunc Log one add
-- statement:
--   The Nilp Exp Log construction uses the exp trunc Log one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpLogSeries.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NilpotentExpLogSeries.lean#L90-L115

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
open GlobalTheory GlobalTheory.NilpExpLog

theorem GlobalTheory.NilpExpLog.exp_truncLog_one_add : ∀ (A : Type) [Ring A] [Algebra ℚ A] (D : ℕ) (n : A), n ^ D = 0 →
    IsNilpotent.exp (∑ j ∈ Finset.range D, ((-1 : ℚ) ^ j / ((j : ℚ) + 1)) • n ^ (j + 1)) = 1 + n := by sorry
