-- Prove2me | Theorems.hex_60.hex_51.Thm_MultiProjectiveCoordinates_levi_shift
-- name    : MultiProjectiveCoordinates.levi_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:19.324663+00:00
-- url     : https://prove2.me/theorems/60517aab-dee1-5860-b909-143c5162f907
-- title:
--   Multi Projective Coordinates: levi shift
-- statement:
--   The Multi Projective Coordinates construction uses the levi shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/HermitianLineShiftProperties.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/HermitianLineShiftProperties.lean#L7-L17

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalEqZeroOfMem
import Definitions.hex_c7.hex_3d.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_HermitianLineShiftProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology

theorem MultiProjectiveCoordinates.levi_shift {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (A : HermLine ι) (t : ℝ)
    {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (w : (Σ k, ι k) → ℂ) :
    leviForm (fun z => Real.log ((shiftH A t).h z)) z w = leviForm (fun z => Real.log (A.h z)) z w := by sorry
