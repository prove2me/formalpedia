-- Prove2me | Theorems.hex_67.hex_ac.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_nonneg__e3e6e373c41d
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_nonneg__e3e6e373c41d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:21:20.824633+00:00
-- url     : https://prove2.me/theorems/67ac65be-76d6-5f28-b015-0a806969002f
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N nonneg  e3e6e373c41d: P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N nonneg  e3e6e373c41d
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N nonneg  e3e6e373c41d construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap S0 Int S g N nonneg  e3e6e373c41d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/IntSOfSIntFin.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/IntSOfSIntFin.lean#L33-L33

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
open Formalism.QuantumDeterminants

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_nonneg__e3e6e373c41d {k r : ℕ} (g : Mat k r) : 0 ≤ Formalism.FourierDecayAlt.B.gN g := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«S0».«IntS».«gN_nonneg'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_S0_IntS_gN_nonneg__e3e6e373c41d
