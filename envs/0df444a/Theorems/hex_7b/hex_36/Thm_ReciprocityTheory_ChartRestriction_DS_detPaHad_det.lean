-- Prove2me | Theorems.hex_7b.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_detPaHad_det
-- name    : ReciprocityTheory.ChartRestriction.DS.detPaHad_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:56:54.325186+00:00
-- url     : https://prove2.me/theorems/7b36c49b-1740-5dec-a7a2-a8d2b9f10202
-- title:
--   DS: det Pa Had det
-- statement:
--   The DS construction uses the det Pa Had det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPaHadApply.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/DetPaHadApply.lean#L32-L35

import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Definitions.hex_a4.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPaHadApply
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.detPaHad_det (s : Fin n → Fin n → ℂ) : LinearMap.det (detPaHad s) = ∏ i, ∏ j, s i j := by sorry
