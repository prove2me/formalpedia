-- Prove2me | Theorems.hex_ab.hex_2a.Thm_GlobalTheory_DepthExt_map_sq
-- name    : GlobalTheory.DepthExt.map_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:47:51.704152+00:00
-- url     : https://prove2.me/theorems/ab2ab60b-91c4-5481-b0a4-36433e695a9f
-- title:
--   Depth Ext: map sq
-- statement:
--   The Depth Ext construction uses the map sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsChartPull.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsChartPull.lean#L82-L88

import Mathlib
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_b4.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JetSubstPCompJetBC
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_22.hex_56.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetSubPf
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_a8.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsoIntegralModelsMatchingLieBases
import Definitions.hex_65.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionBaseChange
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFramesCoefficientRingBaseChange
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsFrameGCoefficientRingBaseChange
import Definitions.hex_6b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CubeFramesMoveToPullbackTriple
import Definitions.hex_bf.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionIffPullback
import Definitions.hex_89.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameFirstPartialLawIffPullback
import Definitions.hex_6d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullback
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Definitions.hex_b2.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AdjointSeriesFramesPullback
import Definitions.hex_57.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NabValNMap
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_11.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRawChartBaseChangeJetPoints
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_a2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsChartPull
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open IsDedekindDomain
open GlobalTheory GlobalTheory.DepthExt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.DepthExt.map_sq {V K V' K' σ : Type} [CommRing V] [CommRing K] [CommRing V'] [CommRing K'] {f : V →+* K}
    {f' : V' →+* K'} {φ : K →+* K'} {ψ : V →+* V'} (h : ∀ a, f' (ψ a) = φ (f a)) {g : MvPowerSeries σ V}
    {g' : MvPowerSeries σ K} (hg : g' = MvPowerSeries.map f g) :
    MvPowerSeries.map f' (MvPowerSeries.map ψ g) =
      MvPowerSeries.map (algebraMap K' K') (MvPowerSeries.map φ g') := by sorry
