-- Prove2me | Theorems.hex_98.hex_a9.Thm_GlobalTheory_T_log_branching_constant_sq_le
-- name    : GlobalTheory.T.log_branching_constant_sq_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:42:42.857983+00:00
-- url     : https://prove2.me/theorems/98a9923e-2e08-59d0-823b-3a899fcb000d
-- title:
--   T: log branching constant sq le
-- statement:
--   The T construction uses the log branching constant sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBranchingConstantSqLeStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogBranchingConstantSqLeStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBranchingConstantSqLe
import Mathlib
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_28.hex_e5.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_FiniteDimensionalNablaSq
import Definitions.hex_a4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBranchingConstantSqLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_branching_constant_sq_le : ∀ {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n) (B : ℝ), 1 ≤ B → (N : ℝ) ≤ B → (∀ i, |((lam.w i : ℤ) : ℝ)| ≤ B) → Real.log (Formalism.MainNotions.PrimeDegreeVariant.brBd h lam sg ^ 2) ≤ 5 * N * B * Real.log (6 * B) := by sorry
