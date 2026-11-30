-- Prove2me | Theorems.hex_9a.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_dk_props
-- name    : ReciprocityTheory.ChartRestriction.DS.dk_props
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:40:19.740795+00:00
-- url     : https://prove2.me/theorems/9a6207d2-8cfe-5be1-a97c-f2cc49fc8b66
-- title:
--   DS: dk props
-- statement:
--   The DS construction uses the dk props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/KSchur.lean#L60-L65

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
open CompactHaarProbability

theorem ReciprocityTheory.ChartRestriction.DS.dk_props (ε : Fin n → Bool) :
    IsProbabilityMeasure (dk ε) ∧ (∀ k : KG ε, Measure.map (fun x => k * x) (dk ε) = dk ε) ∧
      (∀ k : KG ε, Measure.map (fun x => x * k) (dk ε) = dk ε) ∧
      Measure.map (fun x : KG ε => x⁻¹) (dk ε) = dk ε := by sorry
