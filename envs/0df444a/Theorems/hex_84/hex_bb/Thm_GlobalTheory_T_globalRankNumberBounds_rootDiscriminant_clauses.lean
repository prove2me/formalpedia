-- Prove2me | Theorems.hex_84.hex_bb.Thm_GlobalTheory_T_globalRankNumberBounds_rootDiscriminant_clauses
-- name    : GlobalTheory.T.globalRankNumberBounds_rootDiscriminant_clauses
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:42:40.94238+00:00
-- url     : https://prove2.me/theorems/84bbe42f-b596-5d5d-a3ff-4293edde7b75
-- title:
--   T: global Rank Number Bounds root Discriminant clauses
-- statement:
--   The T construction uses the global Rank Number Bounds root Discriminant clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsRootDiscriminantClausesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsRootDiscriminantClausesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRootDiscriminantClauses
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_85.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRootDiscriminantClausesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Diag.PG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.globalRankNumberBounds_rootDiscriminant_clauses : ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C : ℝ, 0 < C → ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ m f k lrd Del : ℝ, RankNums x eps CD m f k lrd Del → C * (m * (lrd - Real.log 2)) ≤ k ∧ C * (m ^ 3 * x ^ eps * lrd) ≤ k * Real.log k ^ 2 ∧ lrd ≤ x ^ eps / C := by sorry
