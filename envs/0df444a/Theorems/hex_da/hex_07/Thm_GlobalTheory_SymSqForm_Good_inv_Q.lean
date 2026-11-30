-- Prove2me | Theorems.hex_da.hex_07.Thm_GlobalTheory_SymSqForm_Good_inv_Q
-- name    : GlobalTheory.SymSqForm.Good.inv_Q
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:28:23.942314+00:00
-- url     : https://prove2.me/theorems/da07f538-cdd7-4c62-a627-ae0d11a6fd44
-- title:
--   Good: inv Q
-- statement:
--   The Good construction uses the inv Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L60-L62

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

theorem GlobalTheory.SymSqForm.Good.inv_Q (hf : Good f) (k : Matrix.unitaryGroup (Fin n) ℂ) (x y z w : Fin n → ℂ) :
    f (Q (k.1 *ᵥ x) (k.1 *ᵥ y)) (Q (k.1 *ᵥ z) (k.1 *ᵥ w)) = f (Q x y) (Q z w) := by sorry
