-- Prove2me | Theorems.hex_90.hex_1d.Thm_GlobalTheory_jets_mem_subalgebra_of_finiteType
-- name    : GlobalTheory.jets_mem_subalgebra_of_finiteType
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:21.926697+00:00
-- url     : https://prove2.me/theorems/901d9071-2f4f-50c5-ba1e-33946f17ccd8
-- title:
--   Global Theory: jets mem subalgebra of finite Type
-- statement:
--   The Global Theory construction uses the jets mem subalgebra of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsMemSubalgebraOfFiniteTypeAlgebra.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsMemSubalgebraOfFiniteTypeAlgebra.lean#L7-L34

import Mathlib
import Definitions.hex_7c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsMemSubalgebraOfFiniteTypeAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.jets_mem_subalgebra_of_finiteType : ∀ (k A R : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing R] [Algebra k R] (N : ℕ) (Δ : ℕ → A →ₗ[k] R), Δ 0 1 = 1 → (∀ l, ∀ u w : A, Δ l (u * w) = ∑ p ∈ Finset.range (l + 1), l.choose p • (Δ p u * Δ (l - p) w)) →
 ∃ T : Finset R, ∀ S : Subalgebra k R, (∀ t ∈ T, t ∈ S) → ∀ l < N, ∀ u, Δ l u ∈ S := by sorry
