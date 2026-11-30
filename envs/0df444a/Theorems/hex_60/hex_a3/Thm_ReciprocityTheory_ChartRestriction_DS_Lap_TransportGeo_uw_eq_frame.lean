-- Prove2me | Theorems.hex_60.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uw_eq_frame
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.uw_eq_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:38.378086+00:00
-- url     : https://prove2.me/theorems/60a33f7d-a311-5e0f-b6cd-22dd05d88418
-- title:
--   Transport Geo: uw eq frame
-- statement:
--   The Transport Geo construction uses the uw eq frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L381-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L381-L394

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.uw_eq_frame {z : Fin (2 * r + k + 1) → ℂ} (hT : 0 < Tz k r z) {g : Mat k r}
    (hg : Formalism.MainNotions.S.IsFrameW k r z g) {h : Mat k r} (hh : h ∈ UWset k r z) :
    ∃ h₀ ∈ Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k), h = g * Formalism.MainNotions.S.blockW k r h₀ * g⁻¹ := by sorry
