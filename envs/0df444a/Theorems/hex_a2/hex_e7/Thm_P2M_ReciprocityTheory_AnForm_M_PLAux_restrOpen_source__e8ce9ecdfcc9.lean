-- Prove2me | Theorems.hex_a2.hex_e7.Thm_P2M_ReciprocityTheory_AnForm_M_PLAux_restrOpen_source__e8ce9ecdfcc9
-- name    : P2M_ReciprocityTheory_AnForm_M_PLAux_restrOpen_source__e8ce9ecdfcc9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:00.25983+00:00
-- url     : https://prove2.me/theorems/a2e7374a-5f6b-5d87-9c6f-9ab1b0868484
-- title:
--   P2 M Reciprocity Theory An Form M PLAux restr Open source  e8ce9ecdfcc9: P2 M Reciprocity Theory An Form M PLAux restr Open source  e8ce9ecdfcc9
-- statement:
--   The P2 M Reciprocity Theory An Form M PLAux restr Open source  e8ce9ecdfcc9 construction uses the P2 M Reciprocity Theory An Form M PLAux restr Open source  e8ce9ecdfcc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/IsCompatChartRestrOpen.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/IsCompatChartRestrOpen.lean#L15-L17

import Definitions.hex_d2.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MIntSumCont
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_75.hex_5d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsCompatChartRestrOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.M.PLAux
open MeasureTheory FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
omit [T2Space X] [CompactSpace X]

theorem P2M_ReciprocityTheory_AnForm_M_PLAux_restrOpen_source__e8ce9ecdfcc9 (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {V : Set X} (hV : IsOpen V) :
    (ψ.restrOpen V hV).source = ψ.source ∩ V := by sorry

alias «ReciprocityTheory».«AnForm».«M».«PLAux».«restrOpen_source'» := P2M_ReciprocityTheory_AnForm_M_PLAux_restrOpen_source__e8ce9ecdfcc9
