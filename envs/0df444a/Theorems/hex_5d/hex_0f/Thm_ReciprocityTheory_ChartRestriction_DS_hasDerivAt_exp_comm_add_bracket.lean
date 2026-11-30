-- Prove2me | Theorems.hex_5d.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_exp_comm_add_bracket
-- name    : ReciprocityTheory.ChartRestriction.DS.hasDerivAt_exp_comm_add_bracket
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:57:16.453569+00:00
-- url     : https://prove2.me/theorems/5d0f6de2-d655-525b-a46a-c8d198c3bced
-- title:
--   DS: has Deriv At exp comm add bracket
-- statement:
--   The DS construction uses the has Deriv At exp comm add bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HasDerivAtMexpCommAddBracket.lean#L18-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HasDerivAtMexpCommAddBracket.lean#L18-L74

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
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
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem ReciprocityTheory.ChartRestriction.DS.hasDerivAt_exp_comm_add_bracket (A V X : R) (h : Commute A V) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • (V + (X * A - A * X))))
      (NormedSpace.exp A * V + (X * NormedSpace.exp A - NormedSpace.exp A * X)) 0 := by sorry
