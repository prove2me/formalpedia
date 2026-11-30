-- Prove2me | Theorems.hex_a1.hex_b8.Thm_GlobalTheory_T_exists_normal_subgroup_not_moves_uniform_bound
-- name    : GlobalTheory.T.exists_normal_subgroup_not_moves_uniform_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:23:28.836066+00:00
-- url     : https://prove2.me/theorems/a1b86142-7b58-5a61-851d-2a2f5ea275c5
-- title:
--   T: exists normal subgroup not moves uniform bound
-- statement:
--   The T construction uses the exists normal subgroup not moves uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBoundStatement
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

theorem GlobalTheory.T.exists_normal_subgroup_not_moves_uniform_bound : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L] [Finite G], (∀ (g : G) (x : L), v (g • x) = v x) → ∃ N : Subgroup G, N.Normal ∧ (∀ σ : G, σ ∈ N ↔ ¬ Moves v ⊤ σ) ∧ ∃ i : ℝ≥0, i < 1 ∧ ∀ τ ∈ N, ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ i := by sorry
