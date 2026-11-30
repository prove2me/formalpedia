-- Prove2me | Theorems.hex_62.hex_dd.Thm_GlobalTheory_TorusDegree_degree_locally_constant
-- name    : GlobalTheory.TorusDegree.degree_locally_constant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:09.883815+00:00
-- url     : https://prove2.me/theorems/62dd6efe-fa11-4eb1-8d7b-405f7ac8cdad
-- title:
--   Torus Degree: degree locally constant
-- statement:
--   The Torus Degree construction uses the degree locally constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicSectionContinuousLimit.lean#L91-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodicSectionContinuousLimit.lean#L91-L155

import Mathlib
import Definitions.hex_8a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimitStatement
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Definitions.hex_a6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set
open GlobalTheory GlobalTheory.TorusDegree

theorem GlobalTheory.TorusDegree.degree_locally_constant : ∀ (B : Type) [TopologicalSpace B] (b₀ : B) (J : Type) (O : J → Set (B × ℝ × ℝ)) (s : J → B × ℝ × ℝ → ℂ) (α β : B × ℝ × ℝ → ℂ), (∀ i, IsOpen (O i)) → (∀ q, ∃ i, q ∈ O i) → (∀ i b x y, ((b, x + 1, y) ∈ O i ↔ (b, x, y) ∈ O i) ∧ ((b, x, y + 1) ∈ O i ↔ (b, x, y) ∈ O i)) → (∀ i, ∀ q ∈ O i, s i q ≠ 0) → (∀ i b, ContinuousOn (fun v : ℝ × ℝ => s i (b, v)) {v | (b, v) ∈ O i}) → (∀ i j, ContinuousOn (fun q => s i q / s j q) (O i ∩ O j)) → (∀ b, Continuous (fun v : ℝ × ℝ => α (b, v)) ∧ Continuous (fun v : ℝ × ℝ => β (b, v))) → (∀ i b x y, (b, x, y) ∈ O i → s i (b, x, y) = Complex.exp (α (b, x, y)) * s i (b, x + 1, y) ∧ s i (b, x, y) = Complex.exp (β (b, x, y)) * s i (b, x, y + 1)) → ∀ᶠ b in nhds b₀, α (b, 0, 1) - α (b, 0, 0) - (β (b, 1, 0) - β (b, 0, 0)) = α (b₀, 0, 1) - α (b₀, 0, 0) - (β (b₀, 1, 0) - β (b₀, 0, 0)) := by sorry
