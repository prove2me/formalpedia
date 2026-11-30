-- Prove2me | Theorems.hex_59.hex_45.Thm_GlobalTheory_CoordDivision_seg_apply
-- name    : GlobalTheory.CoordDivision.seg_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:06.261874+00:00
-- url     : https://prove2.me/theorems/5945bd23-f461-4a35-a4ad-7ceb6ce52a20
-- title:
--   Coord Division: seg apply
-- statement:
--   The Coord Division construction uses the seg apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L13-L17

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicVanishingDivisibleCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology Interval
open Filter Metric Set
open GlobalTheory GlobalTheory.CoordDivision

theorem GlobalTheory.CoordDivision.seg_apply {e : ℕ} (k : Fin e) (t : ℝ) (z : Fin e → ℂ) (i : Fin e) :
    seg k t z i = if i = k then (t : ℂ) * z k else z i := by sorry
