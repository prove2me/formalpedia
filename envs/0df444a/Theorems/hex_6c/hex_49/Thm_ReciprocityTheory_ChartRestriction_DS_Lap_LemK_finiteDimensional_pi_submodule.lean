-- Prove2me | Theorems.hex_6c.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_finiteDimensional_pi_submodule
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.finiteDimensional_pi_submodule
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:39:41.917814+00:00
-- url     : https://prove2.me/theorems/6c49ba2c-8504-5115-bcf6-2cd229f2bae3
-- title:
--   Lem K: finite Dimensional pi submodule
-- statement:
--   The Lem K construction uses the finite Dimensional pi submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L63-L69

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.finiteDimensional_pi_submodule (hV : FiniteDimensional ℂ V) :
    FiniteDimensional ℂ (Submodule.pi Set.univ fun _ : Fin n => V) := by sorry
