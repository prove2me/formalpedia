-- Prove2me | Theorems.hex_b5.hex_8d.Thm_GlobalTheory_KFinAvg_exists_isHaarKH
-- name    : GlobalTheory.KFinAvg.exists_isHaarKH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:27:34.246478+00:00
-- url     : https://prove2.me/theorems/b58df2a5-18ad-57ce-8101-ada7b59e82d3
-- title:
--   KFin Avg: exists is Haar KH
-- statement:
--   The KFin Avg construction uses the exists is Haar KH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsHaarProbabilityMaxCompactHermitian.lean#L58-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsHaarProbabilityMaxCompactHermitian.lean#L58-L84

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsHaarProbabilityMaxCompactHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.KFinAvg

theorem GlobalTheory.KFinAvg.exists_isHaarKH : ∀ k r : ℕ, ∃ μ : Measure (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ),
    GlobalTheory.KFinAvg.IsHaarKH k r μ := by sorry
