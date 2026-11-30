-- Prove2me | Theorems.hex_9f.hex_44.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_hpk_apply__2792dec69cea
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_hpk_apply__2792dec69cea
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:39:25.638122+00:00
-- url     : https://prove2.me/theorems/9f44df36-d9e3-5604-87f8-fb471afeaa62
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A hpk apply  2792dec69cea: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A hpk apply  2792dec69cea
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A hpk apply  2792dec69cea construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A hpk apply  2792dec69cea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L50-L52

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA
open Formalism.QuantumDeterminants

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_hpk_apply__2792dec69cea (k r i : ℕ) (hi : i < 2 * r + k + 1) (j : Fin (2 * r + k + 1)) :
    Hpk k r ⟨i, hi⟩ j = if j.val = sg k r i then (if i = r + k then -1 else 1) else 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«DecA».«hpk_apply'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_hpk_apply__2792dec69cea
