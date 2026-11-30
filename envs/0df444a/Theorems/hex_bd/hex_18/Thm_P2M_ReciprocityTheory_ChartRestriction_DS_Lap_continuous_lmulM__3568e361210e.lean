-- Prove2me | Theorems.hex_bd.hex_18.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_continuous_lmulM__3568e361210e
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_continuous_lmulM__3568e361210e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:29.985803+00:00
-- url     : https://prove2.me/theorems/bd18f216-3782-5bd9-aa56-b6229f15e43d
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap continuous lmul M  3568e361210e: P2 M Reciprocity Theory Chart Restriction DS Lap continuous lmul M  3568e361210e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap continuous lmul M  3568e361210e construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap continuous lmul M  3568e361210e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousLmulM.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousLmulM.lean#L10-L13

import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_20.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_Groups
import Definitions.hex_81.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousLmulM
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_continuous_lmulM__3568e361210e {k r : ℕ} (s : Mat k r) : Continuous (Formalism.QuantumDeterminants.lmulM (k := k) (r := r) s) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«continuous_lmulM'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_continuous_lmulM__3568e361210e
