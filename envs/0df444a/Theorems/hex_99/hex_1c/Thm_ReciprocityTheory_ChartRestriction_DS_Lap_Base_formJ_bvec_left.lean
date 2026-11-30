-- Prove2me | Theorems.hex_99.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_formJ_bvec_left
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.formJ_bvec_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:32:19.239156+00:00
-- url     : https://prove2.me/theorems/991ccb54-d354-58de-8a2d-a6cc25b72ccd
-- title:
--   Base: form J bvec left
-- statement:
--   The Base construction uses the form J bvec left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean#L145-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean#L145-L154

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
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
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.formJ_bvec_left (j : Fin (2 * r + k + 1)) (hj : j.val < k) (y : Fin (2 * r + k + 1) → ℂ) :
    formJ k r (bvec j) y = y j := by sorry
