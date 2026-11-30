-- Prove2me | Theorems.hex_63.hex_a5.Thm_PositivityTheory_Xgp_c_bm_exists_local_HoldsOff_mono
-- name    : PositivityTheory.Xgp.c_bm_exists_local.HoldsOff.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:29.555269+00:00
-- url     : https://prove2.me/theorems/63a5af8d-8754-5dd3-8fb5-ff85e66d96c1
-- title:
--   Holds Off: mono
-- statement:
--   The Holds Off construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/InBlockChartOfInChart.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/InBlockChartOfInChart.lean#L17-L20

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_05.hex_08.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_InBlockChartOfInChart
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_local
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Q₀ : Ideal (MRing J)}

theorem PositivityTheory.Xgp.c_bm_exists_local.HoldsOff.mono {G G' : Ideal (MRing J) → Prop} (h : HoldsOff Q₀ G) (hG : ∀ Q, G Q → G' Q) :
    HoldsOff Q₀ G' := by sorry
