-- Prove2me | Theorems.hex_96.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_one_split_c100224c424d
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_one_split_c100224c424d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:06:37.6069+00:00
-- url     : https://prove2.me/theorems/96ebad0f-5e47-470b-b1a2-0ff789c219fe
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Int one split c100224c424d: P2 M Ground Theory Heights  Heights Analytic Limit m Int one split c100224c424d
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Int one split c100224c424d construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Int one split c100224c424d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L95-L102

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_one_split_c100224c424d [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (Ψ : Fin D → LocPot X) (hΨ : ∀ i, IsPotential A (Ψ i)) (S : Set X)
    (hS : ∀ j, MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S)) :
    mInt A Ψ (fun _ => 1) = mInt A Ψ (S.indicator 1) + mInt A Ψ (Sᶜ.indicator 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mInt_one_split» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_one_split_c100224c424d
