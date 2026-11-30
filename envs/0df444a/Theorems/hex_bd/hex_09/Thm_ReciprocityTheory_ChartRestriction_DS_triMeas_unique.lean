-- Prove2me | Theorems.hex_bd.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_triMeas_unique
-- name    : ReciprocityTheory.ChartRestriction.DS.triMeas_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:59:46.22317+00:00
-- url     : https://prove2.me/theorems/bd09fd81-1075-5e9d-b1e5-46d580b2517a
-- title:
--   DS: tri Meas unique
-- statement:
--   The DS construction uses the tri Meas unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L233-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L233-L255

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
open PositiveTriangularSet

theorem ReciprocityTheory.ChartRestriction.DS.triMeas_unique (κ : Measure (TriCo N)) (hκ0 : κ (triPos N)ᶜ = 0)
    (hfin : ∀ K : Set (TriCo N), IsCompact K → K ⊆ triPos N → κ K < ⊤)
    (hinv : ∀ t0 ∈ triPos N, Measure.map (fun t : TriCo N => triCoOf (upMat t * upMat t0)) κ = κ) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ κ = c • triMeas N := by sorry
