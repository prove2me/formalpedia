-- Prove2me | Theorems.hex_cc.hex_6c.Thm_GlobalTheory_separated_roots_additive_poly
-- name    : GlobalTheory.separated_roots_additive_poly
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:22:13.245317+00:00
-- url     : https://prove2.me/theorems/cc6c8a75-c02c-4827-adda-01bef699ae71
-- title:
--   Global Theory: separated roots additive poly
-- statement:
--   The Global Theory construction uses the separated roots additive poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeparatedRootsAdditivePoly.lean#L10-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeparatedRootsAdditivePoly.lean#L10-L51

import Mathlib
import Definitions.hex_5c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetManySeparatedPointsStatement
import Definitions.hex_f2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FewRootsSmallDiscStatement
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardRootsClosedBallBoundsUltrametricStatement
import Definitions.hex_ba.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeparatedRootsAdditivePoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Classical
open GlobalTheory

theorem GlobalTheory.separated_roots_additive_poly : ∀ (l : ℕ) [Fact l.Prime] (E M h : ℕ) (a : ℕ → ℂ_[l]) (ρ : ℝ), M + h ≤ E → (∀ k, k ≤ E → ‖a k‖ ≤ 1) → ‖a (M + h)‖ = 1 → 0 < ρ → ρ < 1 → ‖a M‖ * ρ ^ l ^ M = ‖(l : ℂ_[l])‖ → (∀ k, M < k → k ≤ E → ‖a k‖ * ρ ^ l ^ k < ‖(l : ℂ_[l])‖) → ∃ Z : Finset ℂ_[l], l ^ h ≤ Z.card ∧ (∀ W ∈ Z, ‖W‖ ≤ 1 ∧ ∑ k ∈ Finset.range (E + 1), a k * W ^ l ^ k = 0) ∧ ∀ W ∈ Z, ∀ W' ∈ Z, W ≠ W' → ρ < ‖W - W'‖ := by sorry
