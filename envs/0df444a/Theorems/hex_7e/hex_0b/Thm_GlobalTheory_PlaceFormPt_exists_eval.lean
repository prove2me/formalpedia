-- Prove2me | Theorems.hex_7e.hex_0b.Thm_GlobalTheory_PlaceFormPt_exists_eval
-- name    : GlobalTheory.PlaceFormPt.exists_eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:10:49.831697+00:00
-- url     : https://prove2.me/theorems/7e0bebd9-ceb3-5bd7-a40c-e4b02376c2ec
-- title:
--   Place Form Pt: exists eval
-- statement:
--   The Place Form Pt construction uses the exists eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L285-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/FormalGroupPointsOfIntegralChartSpec.lean#L285-L298

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_ce.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniversalJetCoordinatesPullback
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_ff.hex_7b.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartDataPf
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFormPt

theorem GlobalTheory.PlaceFormPt.exists_eval {V : Type} [CommRing V] [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
    {d n : ℕ} (a : Fin n → Pt V 0 d) (ha : ∀ i j, MvPowerSeries.constantCoeff (a i j) ∈ maximalIdeal V) :
    ∃ χ : PS V n d →ₐ[V] V, (∀ p, χ (MvPowerSeries.X p) = MvPowerSeries.constantCoeff (a p.1 p.2)) ∧
      (∀ f, χ f = MvPowerSeries.constantCoeff (evV a f)) ∧
      ∀ f, MvPowerSeries.constantCoeff f = 0 → χ f ∈ maximalIdeal V := by sorry
