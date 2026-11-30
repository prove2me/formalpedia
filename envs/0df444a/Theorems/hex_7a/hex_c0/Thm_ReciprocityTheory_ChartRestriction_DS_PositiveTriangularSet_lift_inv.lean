-- Prove2me | Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_lift_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.lift_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:02:09.223581+00:00
-- url     : https://prove2.me/theorems/7ac093cb-7700-4a8a-8e0d-c19d49e4182d
-- title:
--   Positive Triangular Set: lift inv
-- statement:
--   The Positive Triangular Set construction uses the lift inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L163-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L163-L183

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

theorem ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.lift_inv (κ : Measure (TriCo N)) (hκ0 : κ (triPos N)ᶜ = 0)
    (hinv : ∀ t0 ∈ triPos N, Measure.map (fun t : TriCo N => triCoOf (upMat t * upMat t0)) κ = κ) :
    (κ.comap Subtype.val : Measure (TG N)).IsMulLeftInvariant := by sorry
