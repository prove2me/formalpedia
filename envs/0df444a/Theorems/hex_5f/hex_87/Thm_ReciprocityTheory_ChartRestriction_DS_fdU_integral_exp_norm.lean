-- Prove2me | Theorems.hex_5f.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integral_exp_norm
-- name    : ReciprocityTheory.ChartRestriction.DS.fdU_integral_exp_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:56:48.740858+00:00
-- url     : https://prove2.me/theorems/5f870e16-b99f-57da-88b2-47e567b8c474
-- title:
--   DS: fd U integral exp norm
-- statement:
--   The DS construction uses the fd U integral exp norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L14-L20

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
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

theorem ReciprocityTheory.ChartRestriction.DS.fdU_integral_exp_norm {c : ℝ} (hc : 0 < c) :
    ∫ x : ℂ, Real.exp (-c * ‖x‖) = Real.pi * c ^ (-2 : ℝ) * Real.Gamma 3 := by sorry
