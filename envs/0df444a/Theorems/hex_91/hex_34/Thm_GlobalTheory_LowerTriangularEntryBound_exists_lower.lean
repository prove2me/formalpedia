-- Prove2me | Theorems.hex_91.hex_34.Thm_GlobalTheory_LowerTriangularEntryBound_exists_lower
-- name    : GlobalTheory.LowerTriangularEntryBound.exists_lower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:06.795859+00:00
-- url     : https://prove2.me/theorems/9134c659-12ca-4c79-a8db-e9bab2f1abbe
-- title:
--   Lower Triangular Entry Bound: exists lower
-- statement:
--   The Lower Triangular Entry Bound construction uses the exists lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLower.lean#L5-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLower.lean#L5-L36

import Mathlib
import Definitions.hex_01.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LowerTriangularEntryBound

theorem GlobalTheory.LowerTriangularEntryBound.exists_lower {n : ℕ} (f : (Fin n → ℂ) → ℝ) (hc : Continuous f)
    (hh : ∀ (t : ℝ) (x : Fin n → ℂ), f (t • x) = t ^ (2 : ℕ) * f x)
    (hp : ∀ x : Fin n → ℂ, x ≠ 0 → 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℂ, c * ‖x‖ ^ 2 ≤ f x := by sorry
