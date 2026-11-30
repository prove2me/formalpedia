-- Prove2me | Theorems.hex_67.hex_2f.Thm_MultiProjectiveCoordinates_supMet_pos_log
-- name    : MultiProjectiveCoordinates.supMet_pos_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:29.037352+00:00
-- url     : https://prove2.me/theorems/672f43a9-b231-5a0d-b49c-9481d8bb4100
-- title:
--   Multi Projective Coordinates: sup Met pos log
-- statement:
--   The Multi Projective Coordinates construction uses the sup Met pos log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/SupMetricCombinationBound.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/SupMetricCombinationBound.lean#L8-L19

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_7d.hex_27.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_SupMetricCombinationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open MultiProjectiveCoordinates

theorem MultiProjectiveCoordinates.supMet_pos_log {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {𝕜 : Type} [NormedField 𝕜]
    (z : (Σ k, ι k) → 𝕜) (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (a : K → ℤ) :
    0 < supMet a z ∧ Real.log (supMet a z) = ∑ k, (a k : ℝ) * Real.log ‖fun i : ι k => z ⟨k, i⟩‖ := by sorry
