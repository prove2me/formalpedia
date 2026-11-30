-- Prove2me | Theorems.hex_4c.hex_f7.Thm_GlobalTheory_SBInvSpan_span_translates_of_invariant
-- name    : GlobalTheory.SBInvSpan.span_translates_of_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:58:55.454506+00:00
-- url     : https://prove2.me/theorems/4cf70dfe-0a5c-59f9-91fb-c86abfed605e
-- title:
--   SBInv Span: span translates of invariant
-- statement:
--   The SBInv Span construction uses the span translates of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L287-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean#L287-L334

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical

theorem GlobalTheory.SBInvSpan.span_translates_of_invariant : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ),
    (∀ (X : Matrix (Fin n) (Fin d) k) (c : k), c ≠ 0 → ∃ h : GL (Fin d) k, ∀ Y : Matrix (Fin n) (Fin d) k,
      (∃ (A : Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin d) k), (∀ i j, A i j ∈ 𝒪[k]) ∧ (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔
        ∀ i j, (Y * (h : Matrix (Fin d) (Fin d) k)) i j ∈ 𝒪[k]) →
    ∀ K : Subgroup (GL (Fin n) k), IsOpen (K : Set (GL (Fin n) k)) →
    ∃ A : Set (Matrix (Fin n) (Fin d) k → ℂ), A.Finite ∧ (∀ a ∈ A, a ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k)) ∧
      ∀ φ ∈ GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin d) k), (∀ g ∈ K, ∀ Y, φ ((g : Matrix (Fin n) (Fin n) k) * Y) = φ Y) →
        φ ∈ Submodule.span ℂ {χ : Matrix (Fin n) (Fin d) k → ℂ | ∃ a ∈ A, ∃ h : GL (Fin d) k, χ = fun Y => a (Y * (h : Matrix (Fin d) (Fin d) k))} := by sorry
