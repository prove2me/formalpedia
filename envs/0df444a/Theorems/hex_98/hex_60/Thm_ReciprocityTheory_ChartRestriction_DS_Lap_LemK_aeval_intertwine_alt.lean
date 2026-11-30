-- Prove2me | Theorems.hex_98.hex_60.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aeval_intertwine_alt
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_intertwine_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:17.471159+00:00
-- url     : https://prove2.me/theorems/9860c58c-b4c8-5e8d-a07e-646bf2e85308
-- title:
--   Lem K: aeval intertwine alt
-- statement:
--   The Lem K construction uses the aeval intertwine alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootEq.lean#L185-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/PartialSumRootEq.lean#L185-L189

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_intertwine_alt (T : U₁ →ₗ[ℂ] U₂) (A : Module.End ℂ U₁) (B : Module.End ℂ U₂)
    (h : ∀ x, T (A x) = B (T x)) (p : ℂ[X]) (x : U₁) : T (aeval A p x) = aeval B p (T x) := by sorry
