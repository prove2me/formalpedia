-- Prove2me | Theorems.hex_cd.hex_49.Thm_GlobalTheory_T_finite_orbit_orthogonal_complement
-- name    : GlobalTheory.T.finite_orbit_orthogonal_complement
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:57:35.427804+00:00
-- url     : https://prove2.me/theorems/cd49970f-f5b2-5d43-a83c-f3492ca52977
-- title:
--   T: finite orbit orthogonal complement
-- statement:
--   The T construction uses the finite orbit orthogonal complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrbitOrthogonalComplementStatement.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrbitOrthogonalComplementStatement.lean#L7-L16

import Mathlib
import Definitions.hex_78.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplement
import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_b4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplementStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_orbit_orthogonal_complement : ∀ {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] (ρ : G →* Module.End ℂ V)
    (B : V → V → ℂ) (D : Submodule ℂ V),
    (∀ g, ∀ x ∈ D, ρ g x ∈ D) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z) →
    (∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y) →
    (∀ g, ∀ x ∈ D, ∀ y ∈ D, B (ρ g x) (ρ g y) = B x y) →
    ∀ (K : Subgroup G), ∀ y ∈ D, {x | ∃ k ∈ K, ρ k y = x}.Finite →
    ∃ e ∈ Submodule.span ℂ {x | ∃ k ∈ K, ρ k y = x}, (∀ k ∈ K, ρ k e = e) ∧
      ∀ v ∈ D, (∀ k ∈ K, ρ k v = v) → B e v = B y v := by sorry
