-- Prove2me | Theorems.hex_ba.hex_37.Thm_GlobalTheory_sum_fibre_two_index_bound
-- name    : GlobalTheory.sum_fibre_two_index_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:34:41.88517+00:00
-- url     : https://prove2.me/theorems/ba3712b8-ab20-5eb1-8be2-87bf9b410c7d
-- title:
--   Global Theory: sum fibre two index bound
-- statement:
--   The Global Theory construction uses the sum fibre two index bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFibreTwoIndexEncardBound.lean#L6-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumFibreTwoIndexEncardBound.lean#L6-L55

import Mathlib
import Definitions.hex_b4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumFibreTwoIndexEncardBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal Classical
open GlobalTheory

theorem GlobalTheory.sum_fibre_two_index_bound : ∀ (α Θ : Type) (S : Finset α) (xf yf : α → ℕ) (Φ : α → Θ) (Tr : ℕ → ℕ → Set Θ) (f : α → ℝ) (B₁ B₂ : ℕ → ℝ) (R₁ R₂ : Finset ℕ), (∀ a ∈ S, 0 ≤ f a) → (∀ a ∈ S, xf a ∈ R₁ ∧ yf a ∈ R₂ ∧ Φ a ∈ Tr (xf a) (yf a)) → (∀ a ∈ S, ∑ b ∈ S.filter (fun b => Φ b = Φ a ∧ xf b = xf a ∧ yf b = yf a), f b ≤ B₁ (xf a) * B₂ (yf a)) → ENNReal.ofReal (∑ a ∈ S, f a) ≤ ∑ x ∈ R₁, ∑ y ∈ R₂, (((Tr x y).encard : ℕ∞) : ℝ≥0∞) * ENNReal.ofReal (B₁ x * B₂ y) := by sorry
