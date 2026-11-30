-- Prove2me | Theorems.hex_9f.hex_29.Thm_GlobalTheory_PlaceInt_Kappa_matV_eq_sumP
-- name    : GlobalTheory.PlaceInt.Kappa.matV_eq_sumP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:11:48.272533+00:00
-- url     : https://prove2.me/theorems/9f292342-5535-5d63-ba82-c3d662b27c09
-- title:
--   Kappa: mat V eq sum P
-- statement:
--   The Kappa construction uses the mat V eq sum P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralExponentialSimilitudeGauge.lean#L322-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsIntegralExponentialSimilitudeGauge.lean#L322-L328

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralExponentialSimilitudeGauge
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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
  [CharZero V] {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O)

theorem GlobalTheory.PlaceInt.Kappa.matV_eq_sumP {n m : ℕ} (mu : Matrix (Fin n) (Fin n) O) (x : Fin n → Pt V m d) (hx : ∀ j, GP (x j))
    (i : Fin n) : matV B mu x i = sumP B fun j => comp1 (B.A.act (mu i j)) (x j) := by sorry
