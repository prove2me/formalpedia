-- Prove2me | Theorems.hex_be.hex_bd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_JacB_actR_contDiff__346130b830cb
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_JacB_actR_contDiff__346130b830cb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:24.163948+00:00
-- url     : https://prove2.me/theorems/bebd4a60-d3fb-5009-9e08-4c287bcaa3c6
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Jac B act R cont Diff  346130b830cb: P2 M Reciprocity Theory Chart Restriction DS Jac B act R cont Diff  346130b830cb
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Jac B act R cont Diff  346130b830cb construction uses the P2 M Reciprocity Theory Chart Restriction DS Jac B act R cont Diff  346130b830cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L222-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L222-L236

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
open scoped Matrix.Norms.Operator

theorem P2M_ReciprocityTheory_ChartRestriction_DS_JacB_actR_contDiff__346130b830cb {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    ContDiff ℝ 1 (actR (ε := ε) g) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«JacB».«actR_contDiff'» := P2M_ReciprocityTheory_ChartRestriction_DS_JacB_actR_contDiff__346130b830cb
