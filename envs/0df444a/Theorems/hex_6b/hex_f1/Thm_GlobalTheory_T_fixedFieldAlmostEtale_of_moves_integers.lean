-- Prove2me | Theorems.hex_6b.hex_f1.Thm_GlobalTheory_T_fixedFieldAlmostEtale_of_moves_integers
-- name    : GlobalTheory.T.fixedFieldAlmostEtale_of_moves_integers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:47:55.593587+00:00
-- url     : https://prove2.me/theorems/6bf1cc61-dd49-54c9-a673-5c8bd0e45f75
-- title:
--   T: fixed Field Almost Etale of moves integers
-- statement:
--   The T construction uses the fixed Field Almost Etale of moves integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleOfMovesIntegersStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedFieldAlmostEtaleOfMovesIntegersStatement.lean#L7-L8

import Mathlib
import Definitions.hex_12.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegers
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f1.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedFieldAlmostEtaleOfMovesIntegersStatement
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

theorem GlobalTheory.T.fixedFieldAlmostEtale_of_moves_integers : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ N : Subgroup G, N.Normal → N.FiniteIndex → (∀ σ : G, σ ∉ N → Moves v (Fix L N) σ) → AlmostSep v N := by sorry
