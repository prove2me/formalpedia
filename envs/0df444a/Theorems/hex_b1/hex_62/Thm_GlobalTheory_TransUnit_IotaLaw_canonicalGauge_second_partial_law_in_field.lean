-- Prove2me | Theorems.hex_b1.hex_62.Thm_GlobalTheory_TransUnit_IotaLaw_canonicalGauge_second_partial_law_in_field
-- name    : GlobalTheory.TransUnit.IotaLaw.canonicalGauge_second_partial_law_in_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:31:30.40381+00:00
-- url     : https://prove2.me/theorems/b16248bd-28e3-5cd3-aa75-ed549a419f9c
-- title:
--   Iota Law: canonical Gauge second partial law in field
-- statement:
--   The Iota Law construction uses the canonical Gauge second partial law in field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalIotaSeriesEqQuadraticInversionPartials.lean#L115-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/EvalIotaSeriesEqQuadraticInversionPartials.lean#L115-L138

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartials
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
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.IotaLaw
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {O : Type} [CommRing O] [StarRing O] {B : FB V d O} {n : ℕ}
variable (K : Type) [Field K] [Algebra ℚ K] [Algebra V K] {h : PS K 2 d}

theorem GlobalTheory.TransUnit.IotaLaw.canonicalGauge_second_partial_law_in_field (hh : B.IsCanonGauge K h) (x y z : Sm B n) (hx : GP x.1) (hy : GP y.1) (hz : GP z.1) :
    FB.toK K (evA ![x, y, z] B.ph2) = FB.expS K (ev ![mp K x.1, mp K y.1] h + ev ![mp K x.1, mp K z.1] h
      - ev ![mp K x.1, mp K (y * z).1] h) := by sorry
