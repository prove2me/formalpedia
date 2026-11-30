-- Prove2me | Theorems.hex_8a.hex_db.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_of_isOpen_6914dfb1711a
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_of_isOpen_6914dfb1711a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:28.805633+00:00
-- url     : https://prove2.me/theorems/8adb4f86-c3f1-5c1c-9305-d05a7d165955
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart of is Open 6914dfb1711a: P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart of is Open 6914dfb1711a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart of is Open 6914dfb1711a construction uses the P2 M Ground Theory Heights  Heights Analytic Limit measurable Set chart of is Open 6914dfb1711a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L41-L43

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (hessC)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_of_isOpen_6914dfb1711a (A : FinHolAtlas D X) {S : Set X} (hS : IsOpen S) (j : Fin A.n) :
    MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«measurableSet_chart_of_isOpen» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_measurableSet_chart_of_isOpen_6914dfb1711a
