-- Prove2me | Theorems.hex_c6.hex_71.Thm_DiazModulus_exists_mul_mem_ker_of_mul_sub_smul_mem
-- name    : DiazModulus.exists_mul_mem_ker_of_mul_sub_smul_mem
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:49.427064+00:00
-- url     : https://prove2.me/theorems/c671794b-35dd-5570-aff5-69a01b2ca7db
-- title:
--   Lemma K, lying over: if xa − ε(x)a ∈ M for a character ε of the subalgebra M of a finite-dimensional algebra, then ker ε is stable under multiplication by a
-- statement:
--   Let $k$ be a field, $A$ a finite-dimensional commutative $k$-algebra, $M \subseteq A$ a $k$-subalgebra, $\varepsilon : M \to k$ a $k$-algebra homomorphism and $a \in A$ with $xa - \varepsilon(x)a \in M$ for every $x \in M$. Then for every $x \in M$ with $\varepsilon(x) = 0$, the product $xa$ lies in $M$ and $\varepsilon(xa) = 0$.
-- source:
--   Lemma K of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026) (I = ker ε is the contraction of a maximal ideal of A, since A is finite over M). Standard: lying over for an integral extension. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Lemma K: `I = ker ε` satisfies `I·a ⊆ I` (lying over a maximal ideal of `A`). -/
theorem exists_mul_mem_ker_of_mul_sub_smul_mem {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (M : Subalgebra k A) (ε : M →ₐ[k] k) (a : A)
    (hε : ∀ x : M, (x : A) * a - ε x • a ∈ M) :
    ∀ x : M, ε x = 0 → ∃ y : M, (y : A) = x * a ∧ ε y = 0 := by
  sorry

end DiazModulus
