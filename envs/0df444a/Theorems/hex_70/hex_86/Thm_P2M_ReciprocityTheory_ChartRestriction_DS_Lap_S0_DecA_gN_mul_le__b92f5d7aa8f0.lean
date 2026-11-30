-- Prove2me | Theorems.hex_70.hex_86.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_mul_le__b92f5d7aa8f0
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_mul_le__b92f5d7aa8f0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:41:35.343052+00:00
-- url     : https://prove2.me/theorems/70862348-869f-5e5d-8514-6076a42faf72
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A g N mul le  b92f5d7aa8f0: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A g N mul le  b92f5d7aa8f0
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A g N mul le  b92f5d7aa8f0 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Dec A g N mul le  b92f5d7aa8f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L151-L154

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
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_mul_le__b92f5d7aa8f0 {k r : ℕ} (a b : Mat k r) :
    Formalism.FourierDecayAlt.B.gN (a * b) ≤ Formalism.FourierDecayAlt.B.gN a * Formalism.FourierDecayAlt.B.gN b := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«DecA».«gN_mul_le'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_mul_le__b92f5d7aa8f0
