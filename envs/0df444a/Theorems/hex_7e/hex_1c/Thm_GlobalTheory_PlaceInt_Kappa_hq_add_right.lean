-- Prove2me | Theorems.hex_7e.hex_1c.Thm_GlobalTheory_PlaceInt_Kappa_hq_add_right
-- name    : GlobalTheory.PlaceInt.Kappa.hq_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:11:47.842818+00:00
-- url     : https://prove2.me/theorems/7e1c01ec-43a0-55f2-9602-4e8d4c1b51d4
-- title:
--   Kappa: hq add right
-- statement:
--   The Kappa construction uses the hq add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralExponentialSimilitudeGauge.lean#L163-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralExponentialSimilitudeGauge.lean#L163-L179

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.Kappa
variable {V : Type} [CommRing V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)
  (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] (hi : Function.Injective (algebraMap V K)) (h : PS K 2 d)
variable {B K h}

theorem GlobalTheory.PlaceInt.Kappa.hq_add_right (hh : B.IsCanonGauge K h) {n : ℕ} {x y z : Pt V n d} (hx : GP x) (hy : GP y) (hz : GP z) :
    hq K hi h x (addOf B.G.F y z) = hq K hi h x y + hq K hi h x z := by sorry
