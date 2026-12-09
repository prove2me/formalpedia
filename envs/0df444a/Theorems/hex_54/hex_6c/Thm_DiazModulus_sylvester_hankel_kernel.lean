-- Prove2me | Theorems.hex_54.hex_6c.Thm_DiazModulus_sylvester_hankel_kernel
-- name    : DiazModulus.sylvester_hankel_kernel
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T10:02:37.670679+00:00
-- url     : https://prove2.me/theorems/546c209c-f628-5805-aa74-a52471636bab
-- title:
--   Sylvester's theorem on Hankel forms: the kernel of (f, g) ↦ ψ(fg) on polynomials of degree ≤ m is w·P_{m−ρ} with deg w ≤ ρ, the rank, and ψ vanishes on w·P_{2m−ρ} (any field)
-- statement:
--   Let $k$ be a field, $m \ge 0$, and $\psi : k[X] \to k$ a $k$-linear form. For $j \ge 0$ let $P_j$ be the space of polynomials of degree at most $j$. Let
--   $$K = \{ f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m \}$$
--   be the kernel of the Hankel form $(f, g) \mapsto \psi(fg)$ on $P_m$, and suppose $K \neq 0$. Let $\rho = m + 1 - \dim_k K$ be the rank of the form. Then there is a nonzero polynomial $w$ of degree at most $\rho$ such that
--   $$K = w \cdot P_{m - \rho} \quad\text{and}\quad \psi(w z) = 0 \text{ for all } z \in P_{2m - \rho}.$$
-- source:
--   J. J. Sylvester's theorem on binary forms (1851), in the Hankel-kernel form: the kernel of the catalecticant of a binary form of degree 2m is the multiples of a single form of degree ρ, the rank. Dehomogenised (polynomials of degree ≤ m, so w may have degree < ρ when it has a root at ∞) and over any field. See A. Iarrobino and V. Kanev, Power Sums, Gorenstein Algebras, and Determinantal Loci, Lecture Notes in Mathematics 1721, Springer, 1999, Chapter 1. Step 1 of the degree 2n − 4 configuration theorem of the Diaz modulus mission. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- **Sylvester's theorem on Hankel forms** (dehomogenised, over any field).
Let `ψ` be a linear form on `k[X]` and `K` the kernel of the Hankel form `(f, g) ↦ ψ (f * g)`
on polynomials of degree `≤ m`. If `K ≠ 0` and `ρ = m + 1 - dim K` is the rank of the form,
then `K = w · P_{m-ρ}` for a nonzero `w` of degree `≤ ρ`, and `ψ` vanishes on `w · P_{2m-ρ}`.
Here `P_j = degreeLT k (j + 1)`. -/
theorem sylvester_hankel_kernel {k : Type*} [Field k] (ψ : k[X] →ₗ[k] k) (m ρ : ℕ)
    (K : Submodule k k[X])
    (hK : ∀ f : k[X], f ∈ K ↔
      f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0)
    (hne : K ≠ ⊥) (hρ : ρ + Module.finrank k K = m + 1) :
    ∃ w : k[X], w ≠ 0 ∧ w.natDegree ≤ ρ ∧
      (∀ f : k[X], f ∈ K ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) ∧
      ∀ z ∈ degreeLT k (2 * m + 1 - ρ), ψ (w * z) = 0 := by
  sorry

end DiazModulus
