-- Prove2me | Theorems.hex_b3.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_prodShift_eq_aeval_prod
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.prodShift_eq_aeval_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:49.136264+00:00
-- url     : https://prove2.me/theorems/b3847e0f-030e-5f7d-b2fd-9dbeb4703fa1
-- title:
--   Lem K: prod Shift eq aeval prod
-- statement:
--   The Lem K construction uses the prod Shift eq aeval prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L101-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L101-L106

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
variable {X' : Type*} [AddCommGroup X'] [Module ℂ X']

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.prodShift_eq_aeval_prod (A : Module.End ℂ X') (θ : Fin n → ℝ) :
    prodShift A θ = aeval A (∏ t, (X - C ((θ t : ℝ) : ℂ))) := by sorry
