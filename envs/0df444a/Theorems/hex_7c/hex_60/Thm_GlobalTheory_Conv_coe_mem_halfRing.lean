-- Prove2me | Theorems.hex_7c.hex_60.Thm_GlobalTheory_Conv_coe_mem_halfRing
-- name    : GlobalTheory.Conv.coe_mem_halfRing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:02:36.613057+00:00
-- url     : https://prove2.me/theorems/7c60e81e-c201-4ad1-8f40-2d03c9d34526
-- title:
--   Conv: coe mem half Ring
-- statement:
--   The Conv construction uses the coe mem half Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfForallExistsLsumETwoPi.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/EqZeroOfForallExistsLsumETwoPi.lean#L98-L103

import Mathlib
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemPuncturedRingIffPowerSeriesPart
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries LaurentSeries Topology
open Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (eTwoPi SumsAt)
noncomputable section
open GlobalTheory GlobalTheory.Conv

theorem GlobalTheory.Conv.coe_mem_halfRing {T : ℝ} {p : ℂ⟦X⟧} :
    (p : ℂ⸨X⸩) ∈ halfRing T ↔ ∀ w : ℂ, T < w.im → ∃ x, SumsAt p w x := by sorry
