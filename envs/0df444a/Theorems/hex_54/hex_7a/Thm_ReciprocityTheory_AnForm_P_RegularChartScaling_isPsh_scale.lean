-- Prove2me | Theorems.hex_54.hex_7a.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_isPsh_scale
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.isPsh_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:45:44.050747+00:00
-- url     : https://prove2.me/theorems/547aeb23-6dfc-44da-9fce-c661dfa4d5ca
-- title:
--   Regular Chart Scaling: is Psh scale
-- statement:
--   The Regular Chart Scaling construction uses the is Psh scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L18-L30

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_3e.hex_6c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.RegularChartScaling
open MeasureTheory Metric Filter Topology Set
open ReciprocityTheory.AnForm.A
noncomputable section
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.isPsh_scale {U : Set (Fin D → ℂ)} {φ : (Fin D → ℂ) → ℝ} (h : IsPsh U φ) (c : ℝ) :
    IsPsh {y | c • y ∈ U} (fun y => φ (c • y)) := by sorry
