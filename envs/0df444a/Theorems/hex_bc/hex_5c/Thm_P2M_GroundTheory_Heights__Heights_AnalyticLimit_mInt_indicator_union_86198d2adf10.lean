-- Prove2me | Theorems.hex_bc.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_indicator_union_86198d2adf10
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_indicator_union_86198d2adf10
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:41:32.822116+00:00
-- url     : https://prove2.me/theorems/bc5cebf9-e0fe-571a-bec4-58648a0ff32c
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Int indicator union 86198d2adf10: P2 M Ground Theory Heights  Heights Analytic Limit m Int indicator union 86198d2adf10
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Int indicator union 86198d2adf10 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Int indicator union 86198d2adf10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L81-L93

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_indicator_union_86198d2adf10 [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (Ψ : Fin D → LocPot X) (hΨ : ∀ i, IsPotential A (Ψ i)) (S S' : Set X)
    (hS : ∀ j, MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S))
    (hS' : ∀ j, MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S'))
    (hd : Disjoint S S') :
    mInt A Ψ ((S ∪ S').indicator 1) = mInt A Ψ (S.indicator 1) + mInt A Ψ (S'.indicator 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mInt_indicator_union» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_indicator_union_86198d2adf10
