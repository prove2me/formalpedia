-- Prove2me | Theorems.hex_b9.hex_0e.Thm_GlobalTheory_CoordDivision_seg_mem_ball
-- name    : GlobalTheory.CoordDivision.seg_mem_ball
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:30.484844+00:00
-- url     : https://prove2.me/theorems/b90e6328-e35e-47ba-bff5-56020196583b
-- title:
--   Coord Division: seg mem ball
-- statement:
--   The Coord Division construction uses the seg mem ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L19-L31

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

theorem GlobalTheory.CoordDivision.seg_mem_ball {e : ℕ} {k : Fin e} {z0 z : Fin e → ℂ} {r : ℝ} (hr : 0 < r) (hz0 : z0 k = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : z ∈ ball z0 r) : seg k t z ∈ ball z0 r := by sorry
