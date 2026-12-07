-- Prove2me | Theorems.hex_d9.hex_ce.Thm_GlobalTheory_exists_orthogonal_proj_of_finite_mod_radical
-- name    : GlobalTheory.exists_orthogonal_proj_of_finite_mod_radical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:25:07.810558+00:00
-- url     : https://prove2.me/theorems/d9ceb7ab-6921-5d9c-9c23-cbc9b3c955d9
-- title:
--   Global Theory: exists orthogonal proj of finite mod radical
-- statement:
--   The Global Theory construction uses the exists orthogonal proj of finite mod radical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormOrthogonalDecomposition.lean#L70-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFormOrthogonalDecomposition.lean#L70-L127

import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormOrthogonalDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory

theorem GlobalTheory.exists_orthogonal_proj_of_finite_mod_radical :
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (B : V → V → ℂ) (D : Submodule ℂ V),
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z) →
    (∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y) →
    (∀ x ∈ D, ∀ y ∈ D, B y x = starRingEnd ℂ (B x y)) →
    (∀ x ∈ D, B x x = 0 → ∀ y ∈ D, B y x = 0) →
    ∀ (W : Submodule ℂ V), W ≤ D → ∀ (s : Finset V), (↑s ⊆ (D : Set V)) →
    (∀ w ∈ W, ∃ z ∈ Submodule.span ℂ (s : Set V), B (w - z) (w - z) = 0) →
    ∀ u ∈ D, ∃ a ∈ W, ∀ w ∈ W, B w (u - a) = 0 := by sorry
