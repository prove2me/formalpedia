-- Prove2me | Theorems.hex_94.hex_2f.Thm_GlobalTheory_SymSqForm_Good_smul_right
-- name    : GlobalTheory.SymSqForm.Good.smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:27:46.990305+00:00
-- url     : https://prove2.me/theorems/942fffbf-a354-5ef7-baa0-d162ef4b1f33
-- title:
--   Good: smul right
-- statement:
--   The Good construction uses the smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L54-L55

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

theorem GlobalTheory.SymSqForm.Good.smul_right (hf : Good f) (a : ℂ) (Z W) : f Z (a • W) = star a * f Z W := by sorry
