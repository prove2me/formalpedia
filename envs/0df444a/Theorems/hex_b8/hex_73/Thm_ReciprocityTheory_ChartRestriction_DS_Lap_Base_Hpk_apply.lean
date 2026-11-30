-- Prove2me | Theorems.hex_b8.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.Hpk_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:58:41.376859+00:00
-- url     : https://prove2.me/theorems/b87356f7-beeb-4ecb-aea0-0650d97f2d25
-- title:
--   Base: Hpk apply
-- statement:
--   The Base construction uses the Hpk apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NChart.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/NChart.lean#L37-L42

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants
open scoped Matrix.Norms.Operator
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.Hpk_apply (i j : Fin (2 * r + k + 1)) :
    Hpk k r i j = if j = flipB k r i then sgnB k r i else 0 := by sorry
