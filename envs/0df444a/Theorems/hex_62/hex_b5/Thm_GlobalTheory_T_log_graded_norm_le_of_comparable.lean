-- Prove2me | Theorems.hex_62.hex_b5.Thm_GlobalTheory_T_log_graded_norm_le_of_comparable
-- name    : GlobalTheory.T.log_graded_norm_le_of_comparable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:09:30.686975+00:00
-- url     : https://prove2.me/theorems/62b53909-b755-55b0-ba6a-9f4e1a2aa9aa
-- title:
--   T: log graded norm le of comparable
-- statement:
--   The T construction uses the log graded norm le of comparable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparableStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparableStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_9e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_graded_norm_le_of_comparable : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (m : ℝ), 1 ≤ m → A.PosDef → B.PosDef → (((m : ℂ) • B) - A).PosSemidef → (((m : ℂ) • A) - B).PosSemidef → ∀ i : Fin n, |Real.log (GlobalTheory.GradedNorm.grSq A i) - Real.log (GlobalTheory.GradedNorm.grSq B i)| ≤ 2 * n * Real.log m := by sorry
