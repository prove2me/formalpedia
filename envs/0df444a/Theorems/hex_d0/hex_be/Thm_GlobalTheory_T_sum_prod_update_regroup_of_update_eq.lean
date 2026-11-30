-- Prove2me | Theorems.hex_d0.hex_be.Thm_GlobalTheory_T_sum_prod_update_regroup_of_update_eq
-- name    : GlobalTheory.T.sum_prod_update_regroup_of_update_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:39:19.461482+00:00
-- url     : https://prove2.me/theorems/d0be6d3f-fb9d-4a56-9a72-87406453210c
-- title:
--   T: sum prod update regroup of update eq
-- statement:
--   The T construction uses the sum prod update regroup of update eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProdUpdateRegroupStatement.lean#L5-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProdUpdateRegroupStatement.lean#L5-L13

import Mathlib
import Definitions.hex_18.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdUpdateRegroup
import Mathlib
import Definitions.hex_42.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProdUpdateRegroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_prod_update_regroup_of_update_eq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {m : ι → ℕ} (k : ∀ i, Fin (m i) → X i) (ℓ : ∀ i, Fin (m i) → W i →ₗ[ℂ] ℂ) (i₀ : ι)
    (F F' : (∀ i, X i) → ℂ) (w w' : W i₀)
    (hone : ∀ J : (∀ i, Fin (m i)), ∑ j, ℓ i₀ j w' * F (Function.update (fun i => k i (J i)) i₀ (k i₀ j)) =
      ∑ j, ℓ i₀ j w * F' (Function.update (fun i => k i (J i)) i₀ (k i₀ j)))
    (v : ∀ i, W i), ∑ J : (∀ i, Fin (m i)), (∏ i, ℓ i (J i) (Function.update v i₀ w' i)) * F (fun i => k i (J i)) =
    ∑ J : (∀ i, Fin (m i)), (∏ i, ℓ i (J i) (Function.update v i₀ w i)) * F' (fun i => k i (J i)) := by sorry
