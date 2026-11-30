-- Prove2me | Theorems.hex_70.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmG_card
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.tmG_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:28.12009+00:00
-- url     : https://prove2.me/theorems/705ade67-d78d-59b9-8ac0-e7fc17cca82e
-- title:
--   Lap: tm G card
-- statement:
--   The Lap construction uses the tm G card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TMapSpec.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TMapSpec.lean#L12-L23

import Definitions.hex_28.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmETmapSmooth
import Definitions.hex_31.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TMapSpec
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
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.Lap.tmG_card (n : ℕ) (ε : Fin n → Bool) : ∃ s : Bool, Fintype.card (S7.SgIxV ε s) = S7.q0 ε := by sorry
