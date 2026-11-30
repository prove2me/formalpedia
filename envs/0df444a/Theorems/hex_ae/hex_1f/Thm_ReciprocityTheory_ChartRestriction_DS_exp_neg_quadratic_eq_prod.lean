-- Prove2me | Theorems.hex_ae.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_exp_neg_quadratic_eq_prod
-- name    : ReciprocityTheory.ChartRestriction.DS.exp_neg_quadratic_eq_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:58:26.781954+00:00
-- url     : https://prove2.me/theorems/ae1fae9b-48cc-5f57-89de-e5e22423c341
-- title:
--   DS: exp neg quadratic eq prod
-- statement:
--   The DS construction uses the exp neg quadratic eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L45-L48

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

theorem ReciprocityTheory.ChartRestriction.DS.exp_neg_quadratic_eq_prod {ε : Fin n → Bool} (y : PCoord ε → ℂ) :
    Real.exp (-Qf (0 : Fin n → ℝ) y) =
      ∏ ab : PCoord ε, Real.exp (-wab (0 : Fin n → ℝ) ab.1.1 ab.1.2 * ‖y ab‖ ^ 2) := by sorry
