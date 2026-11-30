-- Prove2me | Theorems.hex_77.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_wab_lower
-- name    : ReciprocityTheory.ChartRestriction.DS.wab_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:02:02.076911+00:00
-- url     : https://prove2.me/theorems/778504ae-9d86-5f77-a5e2-1f9357bd83c0
-- title:
--   DS: wab lower
-- statement:
--   The DS construction uses the wab lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L143-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L143-L153

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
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

theorem ReciprocityTheory.ChartRestriction.DS.wab_lower {ε : Fin n → Bool} {lam : Fin n → ℝ} {h0 : ℝ} (hlam : StrictAnti lam)
    (hgap : GapAtLeast ε lam h0) (ab : PCoord ε) : h0 + 1 ≤ wab lam ab.1.1 ab.1.2 := by sorry
