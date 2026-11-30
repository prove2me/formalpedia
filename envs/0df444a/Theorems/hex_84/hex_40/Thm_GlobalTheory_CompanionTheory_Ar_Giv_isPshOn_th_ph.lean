-- Prove2me | Theorems.hex_84.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPshOn_th_ph
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.isPshOn_th_ph
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:58:11.455994+00:00
-- url     : https://prove2.me/theorems/8440b204-2006-4840-a2e3-05051f923d98
-- title:
--   Giv: is Psh On th ph
-- statement:
--   The Giv construction uses the is Psh On th ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightPshAndBounds.lean#L66-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedWeightPshAndBounds.lean#L66-L87

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_39.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLevi
import Definitions.hex_31.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuSheetLeviNonneg
import Definitions.hex_7c.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartLeviThGe
import Definitions.hex_ab.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PTruncPsh
import Definitions.hex_ec.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PChartMollifiedBounds
import Definitions.hex_e0.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ChartFun
import Definitions.hex_bd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightPshAndBounds
import Theorems.hex_0a.hex_a6.Thm_ReciprocityTheory_AnForm_M_PLAux_analyticAt_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.ChartLeviThGe
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts)
open ReciprocityTheory.AnForm.M.PLAux (analyticAt_compat)
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem GlobalTheory.CompanionTheory.Ar.Giv.isPshOn_th_ph (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A) :
    ReciprocityTheory.AnForm.P.IsPshOn A R.Yo (R.th + LocPot.ofFun R.ph) := by sorry
