-- Prove2me | Theorems.hex_7d.hex_9d.Thm_GlobalTheory_ChartCmp_GaugeDiff_map_ev3
-- name    : GlobalTheory.ChartCmp.GaugeDiff.map_ev3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:37:33.043604+00:00
-- url     : https://prove2.me/theorems/7d9d4101-c460-425c-aebb-243218a2c7a7
-- title:
--   Gauge Diff: map ev3
-- statement:
--   The Gauge Diff construction uses the map ev3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/CanonicalGaugeDifferenceBiadditiveJet.lean#L37-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/CanonicalGaugeDifferenceBiadditiveJet.lean#L37-L41

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_01.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqFormalExpIffAndExistsLog
import Definitions.hex_b0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalChartJetRelUnitOneOnAxes
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonicalGaugeDifferenceBiadditiveJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (transF IsInvPair)
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open MvPowerSeries
open GlobalTheory GlobalTheory.ChartCmp GlobalTheory.ChartCmp.GaugeDiff
variable {R k : Type} [CommRing R] [CommRing k] {d : ℕ} (β : R →+* k)

theorem GlobalTheory.ChartCmp.GaugeDiff.map_ev3 {n : ℕ} (a b c : Pt R n d) (ha : GP a) (hb : GP b) (hc : GP c) (f : PS R 3 d) :
    MvPowerSeries.map β (ev ![a, b, c] f) = ev ![mapPt β a, mapPt β b, mapPt β c] (MvPowerSeries.map β f) := by sorry
