-- Prove2me | Theorems.hex_cc.hex_01.Thm_GlobalTheory_CoordDivision_seg_zero_apply
-- name    : GlobalTheory.CoordDivision.seg_zero_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:15.635225+00:00
-- url     : https://prove2.me/theorems/cc010b18-ecdd-4366-9f88-807e72fe87b4
-- title:
--   Coord Division: seg zero apply
-- statement:
--   The Coord Division construction uses the seg zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L35-L36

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

theorem GlobalTheory.CoordDivision.seg_zero_apply {e : ℕ} (k : Fin e) (z : Fin e → ℂ) : seg k 0 z k = 0 := by sorry
