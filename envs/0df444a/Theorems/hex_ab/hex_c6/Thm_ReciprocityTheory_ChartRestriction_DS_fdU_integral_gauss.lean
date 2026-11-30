-- Prove2me | Theorems.hex_ab.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integral_gauss
-- name    : ReciprocityTheory.ChartRestriction.DS.fdU_integral_gauss
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:04:52.360345+00:00
-- url     : https://prove2.me/theorems/abc6db1f-723e-4811-a882-c3f1fb90b3ca
-- title:
--   DS: fd U integral gauss
-- statement:
--   The DS construction uses the fd U integral gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L28-L33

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

theorem ReciprocityTheory.ChartRestriction.DS.fdU_integral_gauss {b : ℝ} (hb : 0 < b) : ∫ x : ℂ, Real.exp (-b * ‖x‖ ^ 2) = Real.pi / b := by sorry
