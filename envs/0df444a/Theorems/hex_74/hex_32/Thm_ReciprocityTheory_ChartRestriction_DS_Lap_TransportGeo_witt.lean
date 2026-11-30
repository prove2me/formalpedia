-- Prove2me | Theorems.hex_74.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_witt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.witt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:39.750339+00:00
-- url     : https://prove2.me/theorems/743205eb-f4bb-562b-be3c-8560fdce0a40
-- title:
--   Transport Geo: witt
-- statement:
--   The Transport Geo construction uses the witt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L167-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L167-L179

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_61.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueU
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
import Definitions.hex_2e.hex_9c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.witt {x y : Fin (2 * r + k + 1) → ℂ} (hx : inWb k r x) (hy : inWb k r y)
    (hn : herm (Hpk k r) x x = herm (Hpk k r) y y) (h0 : herm (Hpk k r) x x ≠ 0) :
    ∃ b : Mat k r, b ∈ UH (Hpk k r) ∧ ColStd b ∧ b *ᵥ x = y := by sorry
