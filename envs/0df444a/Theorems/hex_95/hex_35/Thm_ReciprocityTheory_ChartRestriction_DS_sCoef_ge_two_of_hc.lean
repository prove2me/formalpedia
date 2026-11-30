-- Prove2me | Theorems.hex_95.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_sCoef_ge_two_of_hc
-- name    : ReciprocityTheory.ChartRestriction.DS.sCoef_ge_two_of_hc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:00:29.711988+00:00
-- url     : https://prove2.me/theorems/95352e1e-f0f8-5b2a-b8b1-eafb4c8c3b25
-- title:
--   DS: s Coef ge two of hc
-- statement:
--   The DS construction uses the s Coef ge two of hc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/SCoefGeTwoOfHc.lean#L26-L37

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

theorem ReciprocityTheory.ChartRestriction.DS.sCoef_ge_two_of_hc {lam : Fin n → ℝ} (hlam : IsHCParam lam) {i : ℕ} (hi : i + 1 < n) :
    2 ≤ sCoef lam i := by sorry
