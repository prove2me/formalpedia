-- Prove2me | Theorems.hex_72.hex_0b.Thm_ReciprocityTheory_AnForm_P_regFamilyC2_of_chart
-- name    : ReciprocityTheory.AnForm.P.regFamilyC2_of_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:22:55.956699+00:00
-- url     : https://prove2.me/theorems/720b2d8f-9fc1-590e-a882-966f6defbc3f
-- title:
--   P: reg Family C2 of chart
-- statement:
--   The P construction uses the reg Family C2 of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineLogLogRegularized.lean#L98-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjectiveLineLogLogRegularized.lean#L98-L146

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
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

theorem ReciprocityTheory.AnForm.P.regFamilyC2_of_chart (j : Fin 2) (K : Set (Fin 1 → ℂ))
    (hK : K ⊆ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' (bdry projectiveLinePairSection)ᶜ) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun t => llT t ∘ (p1.chart j).symm) (llw ∘ (p1.chart j).symm)
        (nhdsWithin 0 (Set.Ioi 0)) K ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (llT t ∘ (p1.chart j).symm))
        (fderiv ℝ (llw ∘ (p1.chart j).symm)) (nhdsWithin 0 (Set.Ioi 0)) K ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (llT t ∘ (p1.chart j).symm)))
        (fderiv ℝ (fderiv ℝ (llw ∘ (p1.chart j).symm))) (nhdsWithin 0 (Set.Ioi 0)) K := by sorry
