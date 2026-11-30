-- Prove2me | Theorems.hex_64.hex_d9.Thm_PositivityTheory_Xgp_c_grad_atlas_mono_bd
-- name    : PositivityTheory.Xgp.c_grad_atlas.mono_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:52:26.715538+00:00
-- url     : https://prove2.me/theorems/64d99a30-6283-5d5e-b8f5-2c134b439811
-- title:
--   c grad atlas: mono bd
-- statement:
--   The c grad atlas construction uses the mono bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCGradAtlas.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCGradAtlas.lean#L10-L29

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d8.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCGradAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_grad_atlas

theorem PositivityTheory.Xgp.c_grad_atlas.mono_bd {r a c C t : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (ht : t ≤ c * r ^ c)
    (h1 : a * |c| ≤ C) (h2 : |c| ≤ C) : a * t ≤ C * r ^ C := by sorry
