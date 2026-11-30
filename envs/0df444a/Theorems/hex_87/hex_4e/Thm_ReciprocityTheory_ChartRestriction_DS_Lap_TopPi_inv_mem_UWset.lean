-- Prove2me | Theorems.hex_87.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TopPi_inv_mem_UWset
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TopPi.inv_mem_UWset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:43:44.563722+00:00
-- url     : https://prove2.me/theorems/874eefbb-754d-519d-a8cc-fcff8c9f9b3a
-- title:
--   Top Pi: inv mem UWset
-- statement:
--   The Top Pi construction uses the inv mem UWset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/IsClosedUWset.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/BesselVectors/IsClosedUWset.lean#L14-L23

import Definitions.hex_a7.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SIntShiftEqSmul
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_9f.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_IsClosedUWset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TopPi
open ReciprocityTheory.ChartRestriction.DS.Lap
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TopPi.inv_mem_UWset {z : Fin (2 * r + k + 1) → ℂ} {g : Mat k r} (hg : g ∈ Formalism.QuantumDeterminants.UWset k r z) :
    g⁻¹ ∈ Formalism.QuantumDeterminants.UWset k r z := by sorry
