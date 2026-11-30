-- Prove2me | Theorems.hex_ab.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_JgJ_entry
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.JgJ_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:35:10.057002+00:00
-- url     : https://prove2.me/theorems/ab5e1ea5-4d87-503b-a2b2-cf71af1d1cbe
-- title:
--   TDAux: Jg J entry
-- statement:
--   The TDAux construction uses the Jg J entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/FrobTranslateLe.lean#L56-L64

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.JgJ_entry (g : Mat k r) (i j : Fin (2 * r + k + 1)) :
    ‖(Formalism.REAL.Jm ε * gᴴ * Formalism.REAL.Jm ε) i j‖ = ‖g j i‖ := by sorry
