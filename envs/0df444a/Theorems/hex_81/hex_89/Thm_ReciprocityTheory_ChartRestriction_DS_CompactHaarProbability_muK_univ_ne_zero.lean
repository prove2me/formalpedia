-- Prove2me | Theorems.hex_81.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_muK_univ_ne_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.muK_univ_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:27:58.473122+00:00
-- url     : https://prove2.me/theorems/8189314d-4315-5ad8-9c26-729756c9001a
-- title:
--   Compact Haar Probability: mu K univ ne zero
-- statement:
--   The Compact Haar Probability construction uses the mu K univ ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L19-L19

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.muK_univ_ne_zero (ε : Fin n → Bool) : muK ε Set.univ ≠ 0 := by sorry
