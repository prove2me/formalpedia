-- Prove2me | Theorems.hex_77.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_lift_fin
-- name    : ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.lift_fin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:02.811756+00:00
-- url     : https://prove2.me/theorems/77fcf205-6d88-5925-9d27-27f1b9b43f3e
-- title:
--   Positive Triangular Set: lift fin
-- statement:
--   The Positive Triangular Set construction uses the lift fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L185-L190

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet

theorem ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.lift_fin (κ : Measure (TriCo N))
    (hfin : ∀ K : Set (TriCo N), IsCompact K → K ⊆ triPos N → κ K < ⊤) :
    IsFiniteMeasureOnCompacts (κ.comap Subtype.val : Measure (TG N)) := by sorry
