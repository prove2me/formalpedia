-- Prove2me | Theorems.hex_85.hex_1f.Thm_GlobalTheory_IntBall_lintegral_hB_one_two_lt_top
-- name    : GlobalTheory.IntBall.lintegral_hB_one_two_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T02:45:36.633672+00:00
-- url     : https://prove2.me/theorems/851f856c-1ae6-4fc7-bd0d-3da66c682311
-- title:
--   Int Ball: lintegral h B one two lt top
-- statement:
--   The Int Ball construction uses the lintegral h B one two lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockTwoLtTop.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockTwoLtTop.lean#L8-L30

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_5f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockTwoLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
open GlobalTheory GlobalTheory.IntBall

theorem GlobalTheory.IntBall.lintegral_hB_one_two_lt_top : ∫⁻ w : Low 2 → ℂ, hB 1 w < ⊤ := by sorry
