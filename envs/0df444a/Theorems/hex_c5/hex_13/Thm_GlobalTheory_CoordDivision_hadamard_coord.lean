-- Prove2me | Theorems.hex_c5.hex_13.Thm_GlobalTheory_CoordDivision_hadamard_coord
-- name    : GlobalTheory.CoordDivision.hadamard_coord
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:27:24.849352+00:00
-- url     : https://prove2.me/theorems/c513b4f7-f4b4-4894-97c1-11c38c5fa298
-- title:
--   Coord Division: hadamard coord
-- statement:
--   The Coord Division construction uses the hadamard coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L41-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicVanishingDivisibleCoord.lean#L41-L102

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

theorem GlobalTheory.CoordDivision.hadamard_coord {e : ℕ} (h : (Fin e → ℂ) → ℂ) (z0 : Fin e → ℂ) (r : ℝ) (k : Fin e) :
    0 < r → z0 k = 0 → AnalyticOnNhd ℂ h (Metric.ball z0 r) →
    (∀ z ∈ Metric.ball z0 r, z k = 0 → h z = 0) →
    ∃ g : (Fin e → ℂ) → ℂ, ContDiffOn ℝ ∞ g (Metric.ball z0 r) ∧
      g z0 = fderiv ℂ h z0 (Pi.single k 1) ∧ ∀ z ∈ Metric.ball z0 r, h z = z k * g z := by sorry
