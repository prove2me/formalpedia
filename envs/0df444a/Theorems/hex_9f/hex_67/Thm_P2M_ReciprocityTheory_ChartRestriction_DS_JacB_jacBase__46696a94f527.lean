-- Prove2me | Theorems.hex_9f.hex_67.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jacBase__46696a94f527
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jacBase__46696a94f527
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:24.10513+00:00
-- url     : https://prove2.me/theorems/9f67ed57-191f-569a-bcf5-16c9af7f40e8
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Jac B jac Base  46696a94f527: P2 M Reciprocity Theory Chart Restriction DS Jac B jac Base  46696a94f527
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Jac B jac Base  46696a94f527 construction uses the P2 M Reciprocity Theory Chart Restriction DS Jac B jac Base  46696a94f527 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L272-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L272-L288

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jacBase__46696a94f527 {ε : Fin n → Bool} (y : PCoord ε → ℂ) :
    |LinearMap.det ((fderiv ℝ (actR (ε := ε) (NormedSpace.exp (pmat y))) 0 :
      (PCoord ε → ℂ) →L[ℝ] (PCoord ε → ℂ)) : (PCoord ε → ℂ) →ₗ[ℝ] (PCoord ε → ℂ))| * Jac y = 1 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«JacB».«jacBase'» := P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jacBase__46696a94f527
