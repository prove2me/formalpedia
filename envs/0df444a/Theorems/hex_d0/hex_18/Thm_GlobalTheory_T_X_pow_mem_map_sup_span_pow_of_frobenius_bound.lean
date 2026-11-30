-- Prove2me | Theorems.hex_d0.hex_18.Thm_GlobalTheory_T_X_pow_mem_map_sup_span_pow_of_frobenius_bound
-- name    : GlobalTheory.T.X_pow_mem_map_sup_span_pow_of_frobenius_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:33:39.7858+00:00
-- url     : https://prove2.me/theorems/d018570d-39e4-4aa1-9ece-38d178cdf3dc
-- title:
--   T: X pow mem map sup span pow of frobenius bound
-- statement:
--   The T construction uses the X pow mem map sup span pow of frobenius bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIdealDegreeBoundStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusIdealDegreeBoundStatement.lean#L5-L6

import Mathlib
import Definitions.hex_b8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBound
import Definitions.hex_3b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIdealDegreeBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.X_pow_mem_map_sup_span_pow_of_frobenius_bound : ∀ {O : Type} [CommRing O] (l : ℕ), 2 ≤ l → ∀ (φ : O⟦X⟧ →ₐ[O] O⟦X⟧), (∀ (f : O⟦X⟧) (m : ℕ), PowerSeries.coeff m (φ f) = if l ∣ m then PowerSeries.coeff (m / l) f else 0) → ∀ (a e h b : ℕ) [NeZero a] (I : ZMod a → Ideal O⟦X⟧), 1 ≤ b → h + b ≤ l → (∀ τ, ∃ s : ℕ, PowerSeries.X ^ s ∈ I τ ⊔ Ideal.span {(l : O⟦X⟧) ^ b}) → (∀ τ, ∀ x ∈ I τ, (PowerSeries.X ^ e + (l : O⟦X⟧)) ^ h * x ∈ (I (τ - 1)).map φ) → ∀ τ, (PowerSeries.X : O⟦X⟧) ^ (e * (h + b)) ∈ (I τ).map φ ⊔ Ideal.span {(l : O⟦X⟧) ^ b} := by sorry
