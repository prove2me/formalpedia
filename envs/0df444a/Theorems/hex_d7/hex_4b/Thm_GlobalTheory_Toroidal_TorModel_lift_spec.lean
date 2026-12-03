-- Prove2me | Theorems.hex_d7.hex_4b.Thm_GlobalTheory_Toroidal_TorModel_lift_spec
-- name    : GlobalTheory.Toroidal.TorModel.lift_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:15:41.976736+00:00
-- url     : https://prove2.me/theorems/d74b04f4-9a10-5e91-aaaf-d3e3df6ff4d4
-- title:
--   Tor Model: lift spec
-- statement:
--   The Tor Model construction uses the lift spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProperToroidalModelStructureMap.lean#L574-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsProperToroidalModelStructureMap.lean#L574-L578

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_TrFormBaseChangeNondegenerate
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O]
  {β : O →+* c.F}
open GlobalTheory.Toroidal.TorModel
variable {Y : Model Xo c β} (T : TorModel Y)

theorem GlobalTheory.Toroidal.TorModel.lift_spec {O' : Type} [CommRing O'] [IsDomain O'] {b' : O →+* O'} {a : ArcIn D l β O' b'} {ϖ : O'}
    {χ'' : Sp (PowerSeries O') ⟶ T.Z.X} (h : IsArcChart Y a ϖ (χ'' ≫ T.b)) :
    χ'' ≫ T.Z.s = spMap (PowerSeries.C (R := O')) ≫ spMap b' ∧
      ∀ x : Sp (PowerSeries O'), χ'' x ∈ abLocus T.Z.t.G ↔ PowerSeries.X ∉ x.asIdeal := by sorry
