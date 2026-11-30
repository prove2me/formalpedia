-- Prove2me | Theorems.hex_57.hex_48.Thm_GlobalTheory_wittVector_natCast_ne_zero
-- name    : GlobalTheory.wittVector_natCast_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:54.301824+00:00
-- url     : https://prove2.me/theorems/5748b135-b141-51da-9ca5-5830e0667836
-- title:
--   Global Theory: witt Vector nat Cast ne zero
-- statement:
--   The Global Theory construction uses the witt Vector nat Cast ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectField.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatLiftModPSqPerfectField.lean#L20-L25

import Mathlib
import Definitions.hex_77.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatLiftModPSqPerfectField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.wittVector_natCast_ne_zero (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] : (p : WittVector p k) ≠ 0 := by sorry
