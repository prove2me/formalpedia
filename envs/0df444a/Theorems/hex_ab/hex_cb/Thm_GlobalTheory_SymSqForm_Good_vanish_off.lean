-- Prove2me | Theorems.hex_ab.hex_cb.Thm_GlobalTheory_SymSqForm_Good_vanish_off
-- name    : GlobalTheory.SymSqForm.Good.vanish_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:27:48.150978+00:00
-- url     : https://prove2.me/theorems/abcbe757-22b2-541b-97c0-0bd93ea4be72
-- title:
--   Good: vanish off
-- statement:
--   The Good construction uses the vanish off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L82-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L82-L100

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}

theorem GlobalTheory.SymSqForm.Good.vanish_off (hf : Good f) (i j k l : Fin n)
    (h : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k))) : f (Q (e i) (e j)) (Q (e k) (e l)) = 0 := by sorry
