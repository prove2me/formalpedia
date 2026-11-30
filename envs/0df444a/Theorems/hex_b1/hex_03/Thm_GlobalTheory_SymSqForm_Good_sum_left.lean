-- Prove2me | Theorems.hex_b1.hex_03.Thm_GlobalTheory_SymSqForm_Good_sum_left
-- name    : GlobalTheory.SymSqForm.Good.sum_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:11:08.777187+00:00
-- url     : https://prove2.me/theorems/b103e99e-a48e-4209-9936-c0caf4fefbd5
-- title:
--   Good: sum left
-- statement:
--   The Good construction uses the sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L183-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L183-L188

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

theorem GlobalTheory.SymSqForm.Good.sum_left {ι : Type} (hf : Good f) (s : Finset ι) (A : ι → Matrix (Fin n) (Fin n) ℂ) (W) :
    f (∑ x ∈ s, A x) W = ∑ x ∈ s, f (A x) W := by sorry
