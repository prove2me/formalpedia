-- Prove2me | Theorems.hex_5f.hex_67.Thm_GlobalTheory_T_exists_isHaarProbabilityMaxCompactHermitian
-- name    : GlobalTheory.T.exists_isHaarProbabilityMaxCompactHermitian
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:45:04.157274+00:00
-- url     : https://prove2.me/theorems/5f67570b-febb-5fb6-97ab-5ee4e2cd31c9
-- title:
--   T: exists is Haar Probability Max Compact Hermitian
-- statement:
--   The T construction uses the exists is Haar Probability Max Compact Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsHaarProbabilityMaxCompactHermitianStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsHaarProbabilityMaxCompactHermitianStatement.lean#L6-L7

import Mathlib
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitian
import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_isHaarProbabilityMaxCompactHermitian : ∀ k r : ℕ, ∃ μ : Measure (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), GlobalTheory.KFinAvg.IsHaarKH k r μ := by sorry
