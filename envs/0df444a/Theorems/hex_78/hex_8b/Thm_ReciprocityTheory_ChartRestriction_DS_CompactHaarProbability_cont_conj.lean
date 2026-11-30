-- Prove2me | Theorems.hex_78.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.cont_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:23:16.445551+00:00
-- url     : https://prove2.me/theorems/788bfd08-69f3-5131-a18c-cb7f5657d7f5
-- title:
--   Compact Haar Probability: cont conj
-- statement:
--   The Compact Haar Probability construction uses the cont conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L130-L131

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

theorem ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.cont_conj (T : KType ε Λ) (P : T.V →L[ℂ] T.V) :
    Continuous fun k : KG ε => T.op k * P * T.op k⁻¹ := by sorry
