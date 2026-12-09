-- Prove2me | Theorems.hex_b0.hex_cb.Thm_DiazModulus_mul_eq_zero_of_isotropic_eigenvector_of_mul_mem
-- name    : DiazModulus.mul_eq_zero_of_isotropic_eigenvector_of_mul_mem
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:50.286389+00:00
-- url     : https://prove2.me/theorems/b0cb47f9-3ff2-5cc6-be70-73648d5be5f4
-- title:
--   Theorem D, Step 7: if ψ₀(xy) is nondegenerate, ψ₀(ι) = 0, ιB ⊆ kι and πA ⊆ B, then ιπ = 0
-- statement:
--   Let $k$ be a field, $A$ a finite-dimensional commutative $k$-algebra, $\psi_0 : A \to k$ a linear form such that $\psi_0(xy) = 0$ for all $y \in A$ implies $x = 0$, $B \subseteq A$ a $k$-subalgebra, and $\iota, \pi \in A$ with $\psi_0(\iota) = 0$, $\iota y \in k\iota$ for every $y \in B$, and $\pi y \in B$ for every $y \in A$. Then $\iota\pi = 0$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 7 (ιπ₀ = 0, from the nondegeneracy of ψ₀). Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 7, first fact: `ιπ₀ = 0`. -/
theorem mul_eq_zero_of_isotropic_eigenvector_of_mul_mem {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k) (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0)
    (B : Subalgebra k A) (ι π : A) (hι0 : ψ₀ ι = 0) (hιB : ∀ y ∈ B, ∃ c : k, ι * y = c • ι)
    (hπ : ∀ y : A, π * y ∈ B) :
    ι * π = 0 := by
  sorry

end DiazModulus
