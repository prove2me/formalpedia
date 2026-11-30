-- Prove2me | Theorems.hex_b9.hex_c2.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_tfa_sign__6fea5b7712fe
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_tfa_sign__6fea5b7712fe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:02:09.193833+00:00
-- url     : https://prove2.me/theorems/b9c2ae47-2462-532a-bc54-d4a9332d3717
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS tfa sign  6fea5b7712fe: P2 M Reciprocity Theory Chart Restriction DS tfa sign  6fea5b7712fe
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS tfa sign  6fea5b7712fe construction uses the P2 M Reciprocity Theory Chart Restriction DS tfa sign  6fea5b7712fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormula.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormula.lean#L30-L34

import Definitions.hex_d1.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Decomp
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_6b.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaM
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open MeasureTheory

theorem P2M_ReciprocityTheory_ChartRestriction_DS_tfa_sign__6fea5b7712fe (ε : Fin n → Bool) (r s : Fin n) :
    (if ε s then (1 : ℂ) else -1) * adjSign ε s r = if ε r then (1 : ℂ) else -1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«tfa_sign'» := P2M_ReciprocityTheory_ChartRestriction_DS_tfa_sign__6fea5b7712fe
