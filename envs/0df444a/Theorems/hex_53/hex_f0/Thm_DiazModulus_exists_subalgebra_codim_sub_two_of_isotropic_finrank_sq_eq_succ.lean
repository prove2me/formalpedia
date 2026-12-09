-- Prove2me | Theorems.hex_53.hex_f0.Thm_DiazModulus_exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ
-- name    : DiazModulus.exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:24:04.669503+00:00
-- url     : https://prove2.me/theorems/53f086af-baf8-5427-bcee-5649d7be7c9a
-- title:
--   Theorem D, Step 6: if dim A = 2c, ψ₀(xy) is nondegenerate, ψ₀(S²) = 0, dim S = c, dim S² = c + 1 and S³ ≠ S², then k[S] has codimension c − 2
-- statement:
--   Let $k$ be a field, $A$ a finite-dimensional commutative $k$-algebra of dimension $2c$, and $\psi_0 : A \to k$ a linear form such that $\psi_0(xy) = 0$ for all $y \in A$ implies $x = 0$. Let $S \subseteq A$ be a subspace with $1 \in S$, $\psi_0(S^2) = 0$, $\dim S = c$, $\dim S^2 = c + 1$ and $S^3 \ne S^2$. Then there are a $k$-subalgebra $B \supseteq S$ with $\dim A = \dim B + (c - 2)$ (subtraction truncated at $0$) and a subspace $I \subseteq S$ with $\dim I + 2 = c$ and $xy \in I$ for all $x \in I$, $y \in B$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 6. Proved from DiazModulus.exists_codim_two_ideal_of_finrank_sq_eq_succ and DiazModulus.finrank_add_finrank_le_of_trace_form_orthogonal. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 6 (algebra): `ρ = 2c`, `dim S = c`, `dim S² = c + 1`, `S³ ≠ S²` force `B = k[S]` of
codimension `c − 2`, and Lemma K's `I` (dim `c − 2`) with `IB ⊆ I`. -/
theorem exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (c : ℕ) (ψ₀ : A →ₗ[k] k) (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0)
    (S : Submodule k A) (h1 : (1 : A) ∈ S) (hψS : ∀ s ∈ S * S, ψ₀ s = 0)
    (hA : Module.finrank k A = 2 * c) (hS : Module.finrank k S = c)
    (h2 : Module.finrank k ↥(S * S) = c + 1) (h3 : S * S * S ≠ S * S) :
    ∃ B : Subalgebra k A, S ≤ Subalgebra.toSubmodule B ∧
      Module.finrank k A = Module.finrank k B + (c - 2) ∧
      ∃ I : Submodule k A, I ≤ S ∧ Module.finrank k I + 2 = c ∧
        ∀ x ∈ I, ∀ y ∈ B, x * y ∈ I := by
  sorry

end DiazModulus
