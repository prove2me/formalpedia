-- Prove2me | Theorems.hex_db.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_pairfun_continuous
-- name    : ReciprocityTheory.ChartRestriction.DS.pairfun_continuous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:58:23.971061+00:00
-- url     : https://prove2.me/theorems/db13ab28-c3a6-5b19-942b-9e1ec259694d
-- title:
--   DS: pairfun continuous
-- statement:
--   The DS construction uses the pairfun continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasicA.lean#L78-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasicA.lean#L78-L133

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_a8.hex_c4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasicA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.pairfun_continuous (ε : Fin n → Bool) (h : ℝ → ℝ) (hc : Continuous h) :
    Continuous (fun z : PCoord ε → ℂ => ∑ a, ∑ b, h (pev z a - pev z b)) := by sorry
