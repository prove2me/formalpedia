-- Prove2me | Theorems.hex_6a.hex_53.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_shifted_aeval_lagrange_eq_zero
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.shifted_aeval_lagrange_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:47.613125+00:00
-- url     : https://prove2.me/theorems/6a53a9fb-8a83-5ed0-8152-2d923f76b457
-- title:
--   Lem K: shifted aeval lagrange eq zero
-- statement:
--   The Lem K construction uses the shifted aeval lagrange eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootEq.lean#L228-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootEq.lean#L228-L234

import Definitions.hex_db.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaCone
import Definitions.hex_16.hex_61.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaProductIdentity
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
import Definitions.hex_7b.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootEq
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
variable {U₁ U₂ : Type*} [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup U₂] [Module ℂ U₂]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.shifted_aeval_lagrange_eq_zero (A : Module.End ℂ U₂) (lam : Fin n → ℝ) (s : Fin n) (h0 : prodShift A (thV lam) = 0)
    (y : U₂) : (A - ((thV lam s : ℝ) : ℂ) • (1 : Module.End ℂ U₂)) (aeval A (k2aQ lam s) y) = 0 := by sorry
