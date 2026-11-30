-- Prove2me | Theorems.hex_d3.hex_30.Thm_ReciprocityTheory_AnForm_P_tendstoUniformlyOn_comp_continuous
-- name    : ReciprocityTheory.AnForm.P.tendstoUniformlyOn_comp_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:23:47.644199+00:00
-- url     : https://prove2.me/theorems/d3302f87-b47d-459b-b6fb-4caf8a620a8f
-- title:
--   P: tendsto Uniformly On comp continuous
-- statement:
--   The P construction uses the tendsto Uniformly On comp continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L82-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L82-L107

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.tendstoUniformlyOn_comp_continuous {α ι Z W : Type*} [PseudoMetricSpace Z] [ProperSpace Z]
    [PseudoMetricSpace W] {l : Filter ι} {K : Set α} (G : Z → W) (hG : Continuous G)
    (F : ι → α → Z) (f : α → Z) (hb : Bornology.IsBounded (f '' K))
    (h : TendstoUniformlyOn F f l K) :
    TendstoUniformlyOn (fun t y => G (F t y)) (fun y => G (f y)) l K := by sorry
