-- Prove2me | Theorems.hex_b8.hex_e9.Thm_ReciprocityTheory_AnForm_P_RegularChartScaling_smul_mem_coordDiv_iff
-- name    : ReciprocityTheory.AnForm.P.RegularChartScaling.smul_mem_coordDiv_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:56:13.123329+00:00
-- url     : https://prove2.me/theorems/b8e98fa8-2653-55de-a1b4-f12c35b49bcf
-- title:
--   Regular Chart Scaling: smul mem coord Div iff
-- statement:
--   The Regular Chart Scaling construction uses the smul mem coord Div iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/RegChartA.lean#L68-L70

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

theorem ReciprocityTheory.AnForm.P.RegularChartScaling.smul_mem_coordDiv_iff {S : Finset (Fin D)} {c : ℝ} (hc : c ≠ 0) (x : Fin D → ℂ) :
    c • x ∈ coordDiv S ↔ x ∈ coordDiv S := by sorry
