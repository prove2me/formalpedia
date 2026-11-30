-- Prove2me | Theorems.hex_b7.hex_25.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_tfa_inner_sum__d26e8362f175
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_tfa_inner_sum__d26e8362f175
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T17:02:20.17269+00:00
-- url     : https://prove2.me/theorems/b725ad2c-cfbb-5043-a01d-544e5fdd625c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS tfa inner sum  d26e8362f175: P2 M Reciprocity Theory Chart Restriction DS tfa inner sum  d26e8362f175
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS tfa inner sum  d26e8362f175 construction uses the P2 M Reciprocity Theory Chart Restriction DS tfa inner sum  d26e8362f175 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormula.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormula.lean#L40-L42

import Definitions.hex_d1.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Decomp
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_6b.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaM
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_tfa_inner_sum__d26e8362f175 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    (x : Fin n → D) (y : D) : inner ℂ (y : H) (((∑ r, x r : D)) : H) = ∑ r, inner ℂ (y : H) ((x r : D) : H) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«tfa_inner_sum'» := P2M_ReciprocityTheory_ChartRestriction_DS_tfa_inner_sum__d26e8362f175
