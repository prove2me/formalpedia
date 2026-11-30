-- Prove2me | Theorems.hex_7f.hex_95.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_JacB_shc_pos__97e860b8fd59
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_JacB_shc_pos__97e860b8fd59
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:32.124125+00:00
-- url     : https://prove2.me/theorems/7f95b25f-f52e-51aa-8b0e-03b74a8527fe
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Jac B shc pos  97e860b8fd59: P2 M Reciprocity Theory Chart Restriction DS Jac B shc pos  97e860b8fd59
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Jac B shc pos  97e860b8fd59 construction uses the P2 M Reciprocity Theory Chart Restriction DS Jac B shc pos  97e860b8fd59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L68-L74

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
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
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_JacB_shc_pos__97e860b8fd59 (u : ℝ) : 0 < shc u := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«JacB».«shc_pos'» := P2M_ReciprocityTheory_ChartRestriction_DS_JacB_shc_pos__97e860b8fd59
