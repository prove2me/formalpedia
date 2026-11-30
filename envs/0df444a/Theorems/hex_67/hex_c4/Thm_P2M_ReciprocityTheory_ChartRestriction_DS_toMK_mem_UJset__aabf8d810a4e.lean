-- Prove2me | Theorems.hex_67.hex_c4.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_toMK_mem_UJset__aabf8d810a4e
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_toMK_mem_UJset__aabf8d810a4e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:15:21.274463+00:00
-- url     : https://prove2.me/theorems/67c4517d-2586-5b6d-a246-99a3e44cb774
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS to MK mem UJset  aabf8d810a4e: P2 M Reciprocity Theory Chart Restriction DS to MK mem UJset  aabf8d810a4e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS to MK mem UJset  aabf8d810a4e construction uses the P2 M Reciprocity Theory Chart Restriction DS to MK mem UJset  aabf8d810a4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SumInnerBasisSqEqAdjoint.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SumInnerBasisSqEqAdjoint.lean#L22-L27

import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_da.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SumInnerBasisSqEqAdjoint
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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_toMK_mem_UJset__aabf8d810a4e {ε : Fin n → Bool} (k : KG ε) : toMK k ∈ UJset ε := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«toMK_mem_UJset'» := P2M_ReciprocityTheory_ChartRestriction_DS_toMK_mem_UJset__aabf8d810a4e
