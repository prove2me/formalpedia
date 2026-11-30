-- Prove2me | Theorems.hex_6d.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_shcAd_fderiv_actR
-- name    : ReciprocityTheory.ChartRestriction.DS.JacB.shcAd_fderiv_actR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:29:36.629586+00:00
-- url     : https://prove2.me/theorems/6d44c49d-06a1-49c1-aab4-ad3dc52161bf
-- title:
--   Jac B: shc Ad fderiv act R
-- statement:
--   The Jac B construction uses the shc Ad fderiv act R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L238-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L238-L268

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

theorem ReciprocityTheory.ChartRestriction.DS.JacB.shcAd_fderiv_actR {ε : Fin n → Bool} (y v : PCoord ε → ℂ) :
    shcAd y (pmat (fderiv ℝ (actR (ε := ε) (NormedSpace.exp (pmat y))) 0 v)) = pmat v := by sorry
