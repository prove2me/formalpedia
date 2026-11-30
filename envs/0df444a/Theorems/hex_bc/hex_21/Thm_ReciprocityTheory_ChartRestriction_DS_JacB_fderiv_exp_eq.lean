-- Prove2me | Theorems.hex_bc.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_fderiv_exp_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.JacB.fderiv_exp_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:33.659421+00:00
-- url     : https://prove2.me/theorems/bc217efe-710b-530f-86db-bef2be599670
-- title:
--   Jac B: fderiv exp eq
-- statement:
--   The Jac B construction uses the fderiv exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L37-L43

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
variable {E 𝔸 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸]

theorem ReciprocityTheory.ChartRestriction.DS.JacB.fderiv_exp_eq {x W D : 𝔸} (h : HasDerivAt (fun s : ℝ => NormedSpace.exp (x + s • W)) D 0) :
    fderiv ℝ (NormedSpace.exp : 𝔸 → 𝔸) x W = D := by sorry
