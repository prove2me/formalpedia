-- Prove2me | Theorems.hex_73.hex_b1.Thm_P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3
-- name    : P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:33.075784+00:00
-- url     : https://prove2.me/theorems/73b19765-3a82-5e55-a48b-a35f1c35009a
-- title:
--   P2 M Reciprocity Theory An Form P fs Pot chart  d3e5fdd5c6a3: P2 M Reciprocity Theory An Form P fs Pot chart  d3e5fdd5c6a3
-- statement:
--   The P2 M Reciprocity Theory An Form P fs Pot chart  d3e5fdd5c6a3 construction uses the P2 M Reciprocity Theory An Form P fs Pot chart  d3e5fdd5c6a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L61-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/ProjLineChartTarget.lean#L61-L66

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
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

theorem P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3 (x : OnePoint ℂ) (j : Fin 2) : ∃ k : Fin 2,
    (∀ w, fsPot.φ x ((p1.chart j).symm w) = fsGk k (fsQ w)) ∧
    ∀ w ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x, k = 1 → w 0 ≠ 0 := by sorry

alias «ReciprocityTheory».«AnForm».«P».«fsPot_chart'» := P2M_ReciprocityTheory_AnForm_P_fsPot_chart__d3e5fdd5c6a3
