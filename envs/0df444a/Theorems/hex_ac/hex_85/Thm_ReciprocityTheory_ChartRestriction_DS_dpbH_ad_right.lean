-- Prove2me | Theorems.hex_ac.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_dpbH_ad_right
-- name    : ReciprocityTheory.ChartRestriction.DS.dpbH_ad_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:56:35.879286+00:00
-- url     : https://prove2.me/theorems/ac856853-8892-5912-96ce-2a7b3167c72d
-- title:
--   DS: dpb H ad right
-- statement:
--   The DS construction uses the dpb H ad right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbB.lean#L185-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPbB.lean#L185-L203

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_52.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.dpbH_ad_right {U : Matrix (Fin n) (Fin n) ℂ} (x : Fin n → ℝ) (hU : Uᴴ * U = 1) (h : ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℂ) :
    dpbH U x h ((U * dpbD x * Uᴴ) * W - W * (U * dpbD x * Uᴴ)) = dpbH U x (fun u => u * h u) W := by sorry
