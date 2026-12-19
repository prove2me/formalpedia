-- Prove2me | Theorems.hex_57.hex_97.Thm_serre_multiplicity_vanishing_reduction_v2
-- name    : serre_multiplicity_vanishing_reduction_v2
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-19T13:39:56.332427+00:00
-- url     : https://prove2.me/theorems/5797480f-4710-547f-8305-2f8ebbdb765e
-- title:
--   Faithfully flat descent and cokernel reduction for Serre vanishing
-- statement:
--   Reduces Serre intersection multiplicity vanishing over a regular local ring to additivity on short exact sequences and the Type 0 non-cokernel regime via countable faithfully flat descent.

import Mathlib

universe u

namespace Module
open CategoryTheory Limits MonoidalCategory TensorProduct
noncomputable def intersectionMultiplicity (R : Type u) [CommRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
    (Module.length R (((Tor (ModuleCat.{u} R) i).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R N))).toNat
end Module

open CategoryTheory Limits MonoidalCategory TensorProduct IsLocalRing

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (M₁ M₂ M₃ N : Type) [AddCommGroup M₁] [Module R M₁] [Module.Finite R M₁]
    [AddCommGroup M₂] [Module R M₂] [Module.Finite R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₃]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃),
    Function.Injective f → Function.Exact f g → Function.Surjective g →
    IsFiniteLength R (M₂ ⊗[R] N) →
    Module.intersectionMultiplicity R M₂ N =
      Module.intersectionMultiplicity R M₁ N + Module.intersectionMultiplicity R M₃ N ∧
    Module.intersectionMultiplicity R N M₂ =
      Module.intersectionMultiplicity R N M₁ + Module.intersectionMultiplicity R N M₃


def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsRegularLocalRing R]
    (M N : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N],
    IsFiniteLength R (M ⊗[R] N) →
    Module.supportDim R M + Module.supportDim R N < ringKrullDim R →
    (∀ (X : Type) [AddCommGroup X] [Module R X] [Module.Finite R X]
      (φ : X →ₗ[R] X) (g : X →ₗ[R] N),
      Function.Injective φ → Function.Exact φ g → Function.Surjective g →
      ¬ IsFiniteLength R (X ⊗[R] M)) →
    (∀ (X : Type) [AddCommGroup X] [Module R X] [Module.Finite R X]
      (φ : X →ₗ[R] X) (g : X →ₗ[R] M),
      Function.Injective φ → Function.Exact φ g → Function.Surjective g →
      ¬ IsFiniteLength R (X ⊗[R] N)) →
    Module.intersectionMultiplicity R M N = 0

theorem serre_multiplicity_vanishing_reduction_v2 : H1 → H2 →
  ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : IsFiniteLength R (TensorProduct R M N))
    (hdim : Module.supportDim R M + Module.supportDim R N < ringKrullDim R),
    Module.intersectionMultiplicity R M N = 0 := by sorry
