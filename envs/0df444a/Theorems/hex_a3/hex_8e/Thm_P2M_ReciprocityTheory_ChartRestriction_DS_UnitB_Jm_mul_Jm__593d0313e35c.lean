-- Prove2me | Theorems.hex_a3.hex_8e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_mul_Jm__593d0313e35c
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_mul_Jm__593d0313e35c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:20:51.062758+00:00
-- url     : https://prove2.me/theorems/a38e1291-8db2-5dac-a54f-b68f7987b5b8
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Unit B Jm mul Jm  593d0313e35c: P2 M Reciprocity Theory Chart Restriction DS Unit B Jm mul Jm  593d0313e35c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Unit B Jm mul Jm  593d0313e35c construction uses the P2 M Reciprocity Theory Chart Restriction DS Unit B Jm mul Jm  593d0313e35c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/UnitarizeD.lean#L14-L18

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_mul_Jm__593d0313e35c (ε : Fin n → Bool) : Jm ε * Jm ε = 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«UnitB».«Jm_mul_Jm'» := P2M_ReciprocityTheory_ChartRestriction_DS_UnitB_Jm_mul_Jm__593d0313e35c
