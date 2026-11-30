-- Prove2me | Theorems.hex_50.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_quad_evU
-- name    : ReciprocityTheory.ChartRestriction.DS.quad_evU
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:02:26.200317+00:00
-- url     : https://prove2.me/theorems/5074c95a-27ac-5f90-9d0b-de5c4189065c
-- title:
--   DS: quad ev U
-- statement:
--   The DS construction uses the quad ev U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L131-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L131-L146

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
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

theorem ReciprocityTheory.ChartRestriction.DS.quad_evU {ε : Fin n → Bool} (z : PCoord ε → ℂ) (c : Fin n → ℂ) :
    star (pevU z *ᵥ c) ⬝ᵥ (pmat z *ᵥ (pevU z *ᵥ c)) = ((∑ a, ‖c a‖ ^ 2 * pev z a : ℝ) : ℂ) := by sorry
