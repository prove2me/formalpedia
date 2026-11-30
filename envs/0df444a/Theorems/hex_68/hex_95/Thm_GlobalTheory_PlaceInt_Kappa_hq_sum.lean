-- Prove2me | Theorems.hex_68.hex_95.Thm_GlobalTheory_PlaceInt_Kappa_hq_sum
-- name    : GlobalTheory.PlaceInt.Kappa.hq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:11:48.488733+00:00
-- url     : https://prove2.me/theorems/6895b5f3-9e60-556b-a38e-0f02bb802a9c
-- title:
--   Kappa: hq sum
-- statement:
--   The Kappa construction uses the hq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralExponentialSimilitudeGauge.lean#L253-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralExponentialSimilitudeGauge.lean#L253-L292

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
variable (B)
variable {B}

theorem GlobalTheory.PlaceInt.Kappa.hq_sum (hh : B.IsCanonGauge K h) (w0 : O) {n m : ℕ} (mu : Matrix (Fin n) (Fin n) O) (N : ℕ)
    (hmu : ∀ j k, ∑ i, star (mu i j) * mu i k = if j = k then (N : O) else 0)
    (x : Fin n → Pt V m d) (hx : ∀ j, GP (x j)) :
    ∑ i, hq K hi h (sumP B fun j => comp1 (B.A.act (mu i j)) (x j))
        (comp1 (B.A.act w0) (sumP B fun j => comp1 (B.A.act (mu i j)) (x j))) =
      N • ∑ j, hq K hi h (x j) (comp1 (B.A.act w0) (x j)) := by sorry
