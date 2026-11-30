-- Prove2me | Theorems.hex_bd.hex_9b.Thm_GlobalTheory_TorsionForm_Hadamard_hadamard
-- name    : GlobalTheory.TorsionForm.Hadamard.hadamard
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:37.156833+00:00
-- url     : https://prove2.me/theorems/bd9bd7e7-35db-5bd9-8883-bcb859a44227
-- title:
--   Hadamard: hadamard
-- statement:
--   The Hadamard construction uses the hadamard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothDifferencePeriodDecomposition.lean#L84-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothDifferencePeriodDecomposition.lean#L84-L108

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Hadamard

theorem GlobalTheory.TorsionForm.Hadamard.hadamard : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E] {B : Set E}, IsOpen B → ∀ {ψ : E → Fin g → ℂ}, ContDiffOn ℝ ∞ ψ B → ∀ {b : E}, b ∈ B → ∀ {m : ℕ} {f : (Fin g → ℂ) → Ext m}, ContDiff ℝ ∞ f → ∃ (φ : Fin g ⊕ Fin g → E → ℂ) (σ : Fin g ⊕ Fin g → Pt E g → Ext m), (∀ k, ContDiffOn ℝ ∞ (φ k) B ∧ φ k b = 0 ∧ ContDiffOn ℝ ∞ (σ k) (cov B g)) ∧ ∀ P ∈ cov B g, f (P.2 + ψ P.1) - f (P.2 + ψ b) = ∑ k, φ k P.1 • σ k P := by sorry
