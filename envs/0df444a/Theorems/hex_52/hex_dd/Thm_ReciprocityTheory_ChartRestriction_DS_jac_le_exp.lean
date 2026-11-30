-- Prove2me | Theorems.hex_52.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_jac_le_exp
-- name    : ReciprocityTheory.ChartRestriction.DS.jac_le_exp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:54:37.258607+00:00
-- url     : https://prove2.me/theorems/52dd67de-b4d0-42f8-8cf3-af23c36cd87a
-- title:
--   DS: jac le exp
-- statement:
--   The DS construction uses the jac le exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBound.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBound.lean#L14-L20

import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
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

theorem ReciprocityTheory.ChartRestriction.DS.jac_le_exp {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    Jac z ≤ Real.exp (((n : ℝ) - 1) * Real.sqrt (2 * (q0 ε : ℝ)) * Real.sqrt (hs (pmat z))) := by sorry
