-- Prove2me | Theorems.hex_51.hex_58.Thm_P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426
-- name    : P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:34:14.543325+00:00
-- url     : https://prove2.me/theorems/515887d5-9574-5f23-ac83-a69f7c8d3583
-- title:
--   P2 M Reciprocity Theory An Form P Tail Chern Bound levi smul  935fdb474426: P2 M Reciprocity Theory An Form P Tail Chern Bound levi smul  935fdb474426
-- statement:
--   The P2 M Reciprocity Theory An Form P Tail Chern Bound levi smul  935fdb474426 construction uses the P2 M Reciprocity Theory An Form P Tail Chern Bound levi smul  935fdb474426 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L22-L36

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426 {f : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (c : ℝ) (hf : ContDiffAt ℝ 2 f z)
    (w : Fin e → ℂ) : levi (fun y => c * f y) z w = c * levi f z w := by sorry

alias «ReciprocityTheory».«AnForm».«P».«TailChernBound».«levi_smul'» := P2M_ReciprocityTheory_AnForm_P_TailChernBound_levi_smul__935fdb474426
