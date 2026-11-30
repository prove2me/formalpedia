-- Prove2me | Theorems.hex_b2.hex_65.Thm_PositivityTheory_HtPt_Ge_chartMon_ne_zero
-- name    : PositivityTheory.HtPt.Ge.chartMon_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:49:10.873229+00:00
-- url     : https://prove2.me/theorems/b26516ae-4613-569c-bb3f-ee6d1fb2e1e6
-- title:
--   Ge: chart Mon ne zero
-- statement:
--   The Ge construction uses the chart Mon ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeTriv.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeTriv.lean#L11-L13

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_11.hex_fb.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Birational
import Definitions.hex_18.hex_7d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FrameExpandLoc
import Definitions.hex_2e.hex_a7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge

theorem PositivityTheory.HtPt.Ge.chartMon_ne_zero {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
    {s : ∀ k, J k} (hs : mseg y s ≠ 0) (a : K → ℤ) : chartMon y s a ≠ 0 := by sorry
