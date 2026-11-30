-- Prove2me | Theorems.hex_78.hex_00.Thm_GlobalTheory_TransUnit_ThetaLaw_quadQ_eq
-- name    : GlobalTheory.TransUnit.ThetaLaw.quadQ_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:04:41.925996+00:00
-- url     : https://prove2.me/theorems/78008110-1fe2-5991-b8e4-740ef9c86902
-- title:
--   Theta Law: quad Q eq
-- statement:
--   The Theta Law construction uses the quad Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalThetaSeriesMulQuadraticPartials.lean#L186-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalThetaSeriesMulQuadraticPartials.lean#L186-L229

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_0e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartials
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
open GlobalTheory.TransUnit
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.PlaceInt.ThetaInt
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.ThetaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB V d O) {n : ℕ}
variable (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}

theorem GlobalTheory.TransUnit.ThetaLaw.quadQ_eq (hh : B.IsCanonGauge K h) (w : O) (p₁ p₂ : (PS V 3 d)ˣ) (h₁ : p₁.val = B.ph1) (h₂ : p₂.val = B.ph2)
    (a b c : zeroPts B n) :
    FB.toK K (quadQ (u3 p₁) (u3 p₂) (Sm.act B w) a.1 b.1 c.1).val =
      (expU K n d (c3 (fun x => negH B K hh x (act0 B w x)) a b c)).val := by sorry
