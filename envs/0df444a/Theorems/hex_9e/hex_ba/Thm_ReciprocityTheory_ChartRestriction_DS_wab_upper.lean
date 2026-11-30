-- Prove2me | Theorems.hex_9e.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_wab_upper
-- name    : ReciprocityTheory.ChartRestriction.DS.wab_upper
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:01:43.636627+00:00
-- url     : https://prove2.me/theorems/9eba26d8-e986-58bd-8d0b-92afb9ac40af
-- title:
--   DS: wab upper
-- statement:
--   The DS construction uses the wab upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L160-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L160-L175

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

theorem ReciprocityTheory.ChartRestriction.DS.wab_upper {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : IsHCParam lam) (ab : PCoord ε) :
    wab lam ab.1.1 ab.1.2 ≤ 2 * lamAbs lam := by sorry
