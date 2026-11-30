-- Prove2me | Theorems.hex_83.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_fix_iff
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.fix_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:35:00.02995+00:00
-- url     : https://prove2.me/theorems/83e3e227-6f3d-5146-9336-a41effc56ce5
-- title:
--   Transport Geo: fix iff
-- statement:
--   The Transport Geo construction uses the fix iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/TransportGeo.lean#L48-L59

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TransportGeo.fix_iff {a : Mat k r} (ha : IsUnit a.det) {x y : Fin (2 * r + k + 1) → ℂ} {t : ℂ}
    (ht : t ≠ 0) (h : a *ᵥ x = t • y) (g : Mat k r) : g *ᵥ x = x ↔ (a * g * a⁻¹) *ᵥ y = y := by sorry
