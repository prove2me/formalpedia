-- Prove2me | Theorems.hex_a6.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecA_gN_eq_norm
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.gN_eq_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:42:48.379854+00:00
-- url     : https://prove2.me/theorems/a6240de8-d3d0-52ad-9db7-f95ab0a61e33
-- title:
--   Dec A: g N eq norm
-- statement:
--   The Dec A construction uses the g N eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L145-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/OneLeGN.lean#L145-L149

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecA.gN_eq_norm {k r : ℕ} (g : Mat k r) : Formalism.FourierDecayAlt.B.gN g = ‖g‖ := by sorry
