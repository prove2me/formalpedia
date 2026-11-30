-- Prove2me | Theorems.hex_8a.hex_30.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_one_le_gN__818869bebd29
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_one_le_gN__818869bebd29
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:20:38.214194+00:00
-- url     : https://prove2.me/theorems/8a30f790-1dfe-50e8-b4ea-3442048434d6
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A one le g N  818869bebd29: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A one le g N  818869bebd29
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A one le g N  818869bebd29 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A one le g N  818869bebd29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L162-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L162-L169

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_one_le_gN__818869bebd29 {k r : ℕ} {g : Mat k r} (hg : g ∈ UH (Hpk k r)) : 1 ≤ Formalism.FourierDecayAlt.B.gN g := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«DecA».«one_le_gN'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_one_le_gN__818869bebd29
