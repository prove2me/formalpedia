-- Prove2me | Theorems.hex_61.hex_1d.Thm_GlobalTheory_SymSqForm_diag_mem
-- name    : GlobalTheory.SymSqForm.diag_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:48.707282+00:00
-- url     : https://prove2.me/theorems/611db4e9-d776-43df-9c84-ffb15bff6a9c
-- title:
--   Sym Sq Form: diag mem
-- statement:
--   The Sym Sq Form construction uses the diag mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L64-L68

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

theorem GlobalTheory.SymSqForm.diag_mem (d : Fin n → ℂ) (hd : ∀ a, star (d a) * d a = 1) :
    diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by sorry
