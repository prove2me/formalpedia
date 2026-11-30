-- Prove2me | Theorems.hex_75.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_OneModel_continuous_of_smooth
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.OneModel.continuous_of_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:42:00.32538+00:00
-- url     : https://prove2.me/theorems/750e09d2-e117-590c-96c3-a5caba630039
-- title:
--   One Model: continuous of smooth
-- statement:
--   The One Model construction uses the continuous of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsomorphicLinesPotentialDifference.lean#L83-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsomorphicLinesPotentialDifference.lean#L83-L97

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_30.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodProjExistsStatementHolds
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_e8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormulaStatement
import Definitions.hex_e1.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionFamilySymmetricStatement
import Definitions.hex_1c.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TelescopingCoordinateDifferenceStatement
import Definitions.hex_0a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDifferenceTendstoZeroStatement
import Definitions.hex_17.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ResolutionStatementHoldsStatement
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Theorems.hex_4f.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_continuous_of_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.OneModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
  GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open scoped ContDiff
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Cmp.OneModel.continuous_of_smooth {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {f : X → ℝ}
    (h : A.Smooth f) : Continuous f := by sorry
