-- Prove2me | Theorems.hex_95.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isCompatChart_atlas
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.isCompatChart_atlas
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:57:21.340423+00:00
-- url     : https://prove2.me/theorems/9571d350-7f03-5427-94ff-fa3ab33b6a9b
-- title:
--   Giv: is Compat Chart atlas
-- statement:
--   The Giv construction uses the is Compat Chart atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalSectionOfPotentialOnModel.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LocalSectionOfPotentialOnModel.lean#L18-L20

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_72.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PChartVelLift
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Definitions.hex_1c.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalSectionOfPotentialOnModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree

theorem GlobalTheory.CompanionTheory.Ar.Giv.isCompatChart_atlas {e : ℕ} {X : Type*} [TopologicalSpace X] (A : FinHolAtlas e X) (j : Fin A.n) :
    IsCompatChart A (A.chart j) := by sorry
