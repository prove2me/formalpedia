-- Prove2me | Theorems.hex_d8.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_abs_le_lamAbs
-- name    : ReciprocityTheory.ChartRestriction.DS.abs_le_lamAbs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:58:20.718138+00:00
-- url     : https://prove2.me/theorems/d8bccfc7-10a2-5e9c-813e-41231c4da819
-- title:
--   DS: abs le lam Abs
-- statement:
--   The DS construction uses the abs le lam Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L155-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L155-L158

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

theorem ReciprocityTheory.ChartRestriction.DS.abs_le_lamAbs (lam : Fin n → ℝ) (a b : Fin n) : |lam a - lam b| ≤ lamAbs lam := by sorry
