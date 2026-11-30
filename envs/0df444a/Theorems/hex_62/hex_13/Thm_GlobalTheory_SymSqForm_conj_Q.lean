-- Prove2me | Theorems.hex_62.hex_13.Thm_GlobalTheory_SymSqForm_conj_Q
-- name    : GlobalTheory.SymSqForm.conj_Q
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:32.420884+00:00
-- url     : https://prove2.me/theorems/6213e821-abc1-45f3-9e73-bca1384de704
-- title:
--   Sym Sq Form: conj Q
-- statement:
--   The Sym Sq Form construction uses the conj Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L31-L35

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

theorem GlobalTheory.SymSqForm.conj_Q (k : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    k * Q x y * kᵀ = Q (k *ᵥ x) (k *ᵥ y) := by sorry
