-- Prove2me | Theorems.hex_67.hex_7f.Thm_UpperTheory_invariant_sesquilinearForm_eq_smul_of_irreducible
-- name    : UpperTheory.invariant_sesquilinearForm_eq_smul_of_irreducible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:22:54.996688+00:00
-- url     : https://prove2.me/theorems/677ff4ba-98a0-4750-a162-493ebfda333b
-- title:
--   Upper Theory: invariant sesquilinear Form eq smul of irreducible
-- statement:
--   The Upper Theory construction uses the invariant sesquilinear Form eq smul of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/InvariantSesquilinearFormEqSmulOfIrreducible.lean#L3-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/InvariantSesquilinearFormEqSmulOfIrreducible.lean#L3-L64

import Mathlib
import Definitions.hex_77.hex_3e.Def_Development_AutomorphicArithmetic_AdelicQuotients_InvariantSesquilinearFormEqSmulOfIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.invariant_sesquilinearForm_eq_smul_of_irreducible :
    ∀ {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (ρ : G →* Module.End ℂ V)
      (_hI : ∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
      (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (_hh : ∀ a b, B b a = star (B a b)) (_hp : ∀ a, a ≠ 0 → 0 < (B a a).re)
      (_hinv : ∀ g a b, B (ρ g a) (ρ g b) = B a b) (B₁ : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ), (∀ g a b, B₁ (ρ g a) (ρ g b) = B₁ a b) → ∃ c : ℂ, ∀ a b, B₁ a b = c * B a b := by sorry
