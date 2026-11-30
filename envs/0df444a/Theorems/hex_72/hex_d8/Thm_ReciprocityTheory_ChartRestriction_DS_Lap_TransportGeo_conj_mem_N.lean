-- Prove2me | Theorems.hex_72.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_conj_mem_N
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.conj_mem_N
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:39.89953+00:00
-- url     : https://prove2.me/theorems/72d8fbbe-ebf6-5bf7-ad65-7217c1fac652
-- title:
--   Transport Geo: conj mem N
-- statement:
--   The Transport Geo construction uses the conj mem N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L201-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L201-L206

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.conj_mem_N {a : Mat k r} (ha : a ∈ UH (Hpk k r)) (h1 : Lev0 a) (h2 : Lev0 a⁻¹) {m : Mat k r}
    (hm : m ∈ Nset k r) : a * m * a⁻¹ ∈ Nset k r := by sorry
