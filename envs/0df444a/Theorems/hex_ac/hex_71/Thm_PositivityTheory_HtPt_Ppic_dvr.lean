-- Prove2me | Theorems.hex_ac.hex_71.Thm_PositivityTheory_HtPt_Ppic_dvr
-- name    : PositivityTheory.HtPt.Ppic.dvr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:15:14.441596+00:00
-- url     : https://prove2.me/theorems/ac71ba0a-0cdc-53b5-80af-632aa4737f28
-- title:
--   Ppic: dvr
-- statement:
--   The Ppic construction uses the dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PpicDvr.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PpicDvr.lean#L84-L85

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationTriplesCompleteDVRTorsion
import Definitions.hex_f4.hex_e8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PquoSplit
import Definitions.hex_d6.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PquoFibre
import Definitions.hex_de.hex_da.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicQuot
import Definitions.hex_15.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicWeight
import Definitions.hex_28.hex_00.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicPic
import Definitions.hex_a2.hex_bd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicTransl
import Definitions.hex_68.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicLamdiff
import Definitions.hex_43.hex_18.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicDvr
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_ce.hex_35.Thm_GlobalTheory_Published_SemiAbelianHomExtension_dvr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open Out
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ppic

theorem PositivityTheory.HtPt.Ppic.dvr : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] (r : V →+* ℂ) (tV : SAB H (Sp V)), GlobalTheory.LN.CDvr V → Function.Surjective r → RingHom.ker r = IsLocalRing.maximalIdeal V → GlobalTheory.LN.PolAt tV (Out.jK V) → ∀ P : AbPart tV (spMap r), IsPrincipal P.tB := by sorry
