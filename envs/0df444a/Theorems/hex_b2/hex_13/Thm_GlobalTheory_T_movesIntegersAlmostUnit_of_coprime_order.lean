-- Prove2me | Theorems.hex_b2.hex_13.Thm_GlobalTheory_T_movesIntegersAlmostUnit_of_coprime_order
-- name    : GlobalTheory.T.movesIntegersAlmostUnit_of_coprime_order
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:05.17285+00:00
-- url     : https://prove2.me/theorems/b2134ab5-73a7-49b6-8a5c-234f471fc6c6
-- title:
--   T: moves Integers Almost Unit of coprime order
-- statement:
--   The T construction uses the moves Integers Almost Unit of coprime order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitOfCoprimeOrderStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitOfCoprimeOrderStatement.lean#L7-L8

import Mathlib
import Definitions.hex_1c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitOfCoprimeOrder
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_20.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitOfCoprimeOrderStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.movesIntegersAlmostUnit_of_coprime_order : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 → ∀ (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ σ : G, (∀ x ∈ F, σ • x = x) → ∀ l : ℕ, Nat.Coprime l p → σ ^ l = 1 → (∃ y : L, σ • y ≠ y) → Moves v ⊤ σ := by sorry
