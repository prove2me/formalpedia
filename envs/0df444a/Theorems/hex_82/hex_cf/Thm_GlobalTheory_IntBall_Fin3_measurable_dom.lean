-- Prove2me | Theorems.hex_82.hex_cf.Thm_GlobalTheory_IntBall_Fin3_measurable_dom
-- name    : GlobalTheory.IntBall.Fin3.measurable_dom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:33.805347+00:00
-- url     : https://prove2.me/theorems/82cfd664-e4f5-5ba3-9336-68d730c3ec18
-- title:
--   Fin3: measurable dom
-- statement:
--   The Fin3 construction uses the measurable dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockRankThreeLtTop.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralCutoffGramBoundMixedBlockRankThreeLtTop.lean#L24-L27

import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankThreeLtTop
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
open GlobalTheory GlobalTheory.IntBall GlobalTheory.IntBall.Fin3

theorem GlobalTheory.IntBall.Fin3.measurable_dom : Measurable dom := by sorry
