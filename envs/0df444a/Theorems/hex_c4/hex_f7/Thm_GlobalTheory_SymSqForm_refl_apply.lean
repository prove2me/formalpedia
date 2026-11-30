-- Prove2me | Theorems.hex_c4.hex_f7.Thm_GlobalTheory_SymSqForm_refl_apply
-- name    : GlobalTheory.SymSqForm.refl_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:27:53.185525+00:00
-- url     : https://prove2.me/theorems/c4f70b91-b38c-5961-b48d-bf6a64b53d8f
-- title:
--   Sym Sq Form: refl apply
-- statement:
--   The Sym Sq Form construction uses the refl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L113-L117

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

theorem GlobalTheory.SymSqForm.refl_apply (u x : Fin n → ℂ) (c : ℂ) :
    (1 - c • vecMulVec u u) *ᵥ x = x - (c * (u ⬝ᵥ x)) • u := by sorry
