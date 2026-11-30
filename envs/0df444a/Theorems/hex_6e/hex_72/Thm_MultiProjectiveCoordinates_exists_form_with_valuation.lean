-- Prove2me | Theorems.hex_6e.hex_72.Thm_MultiProjectiveCoordinates_exists_form_with_valuation
-- name    : MultiProjectiveCoordinates.exists_form_with_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:27:38.922908+00:00
-- url     : https://prove2.me/theorems/6e725a5d-2852-5640-8f26-8d473a2d9238
-- title:
--   Multi Projective Coordinates: exists form with valuation
-- statement:
--   The Multi Projective Coordinates construction uses the exists form with valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/ExistsFormWithValuation.lean#L14-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/RationalSupMetrics/ExistsFormWithValuation.lean#L14-L69

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_24.hex_91.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_AevalCoordProd
import Definitions.hex_3a.hex_31.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_ExistsFormWithValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology

theorem MultiProjectiveCoordinates.exists_form_with_valuation : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω), Birational y → IsRelevant (mCoordIdeal y) → ∀ (a : K → ℤ) (s : Ω), ∃ h : MRing ι, IsFormOff (mCoordIdeal y) h ∧ ∀ (𝕜 : Type) [Field 𝕜] (z : (Σ k, ι k) → 𝕜), aeval z h ≠ 0 → ∃ w, HasVal y a s z w := by sorry
