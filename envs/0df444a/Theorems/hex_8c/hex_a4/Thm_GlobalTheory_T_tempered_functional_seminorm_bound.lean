-- Prove2me | Theorems.hex_8c.hex_a4.Thm_GlobalTheory_T_tempered_functional_seminorm_bound
-- name    : GlobalTheory.T.tempered_functional_seminorm_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:36:40.616666+00:00
-- url     : https://prove2.me/theorems/8ca4a8dd-8710-57f0-a03d-8a6bdec974d1
-- title:
--   T: tempered functional seminorm bound
-- statement:
--   The T construction uses the tempered functional seminorm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalSeminormBoundStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalSeminormBoundStatement.lean#L6-L9

import Mathlib
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBound
import Mathlib
import Definitions.hex_6d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalSeminormBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tempered_functional_seminorm_bound : ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (T : SchwartzMap D ℂ →L[ℂ] ℂ),
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ : SchwartzMap D ℂ,
      ‖T φ‖ ≤ C * ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), SchwartzMap.seminorm ℂ m n φ := by sorry
