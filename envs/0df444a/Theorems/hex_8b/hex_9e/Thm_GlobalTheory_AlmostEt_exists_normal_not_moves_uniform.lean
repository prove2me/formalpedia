-- Prove2me | Theorems.hex_8b.hex_9e.Thm_GlobalTheory_AlmostEt_exists_normal_not_moves_uniform
-- name    : GlobalTheory.AlmostEt.exists_normal_not_moves_uniform
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:13:47.735129+00:00
-- url     : https://prove2.me/theorems/8b9edc0c-f63d-58f3-abda-42c21984e240
-- title:
--   Almost Et: exists normal not moves uniform
-- statement:
--   The Almost Et construction uses the exists normal not moves uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBound.lean#L64-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormalSubgroupNotMovesUniformBound.lean#L64-L84

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound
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
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]

theorem GlobalTheory.AlmostEt.exists_normal_not_moves_uniform :
    ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L]
      [Finite G], (∀ (g : G) (x : L), v (g • x) = v x) →
      ∃ N : Subgroup G, N.Normal ∧ (∀ σ : G, σ ∈ N ↔ ¬ Moves v ⊤ σ) ∧
        ∃ i : ℝ≥0, i < 1 ∧ ∀ τ ∈ N, ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ i := by sorry
