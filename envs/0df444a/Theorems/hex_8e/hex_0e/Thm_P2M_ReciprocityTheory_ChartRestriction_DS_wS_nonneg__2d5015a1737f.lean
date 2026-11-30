-- Prove2me | Theorems.hex_8e.hex_0e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_wS_nonneg__2d5015a1737f
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_wS_nonneg__2d5015a1737f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:13:19.492277+00:00
-- url     : https://prove2.me/theorems/8e0e13fc-2514-4c69-8d9d-9706c59fa9a7
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS w S nonneg  2d5015a1737f: P2 M Reciprocity Theory Chart Restriction DS w S nonneg  2d5015a1737f
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS w S nonneg  2d5015a1737f construction uses the P2 M Reciprocity Theory Chart Restriction DS w S nonneg  2d5015a1737f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FiPmatEqFiOneSmulPmat.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FiPmatEqFiOneSmulPmat.lean#L14-L17

import Definitions.hex_65.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LseConvexOn
import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_wS_nonneg__2d5015a1737f {ε : Fin n → Bool} (z : PCoord ε → ℂ) {i : ℕ} (hi : i ≤ n)
    (S : {S : Finset (Fin n) // S.card = i}) : 0 ≤ wS z hi S := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«wS_nonneg'» := P2M_ReciprocityTheory_ChartRestriction_DS_wS_nonneg__2d5015a1737f
