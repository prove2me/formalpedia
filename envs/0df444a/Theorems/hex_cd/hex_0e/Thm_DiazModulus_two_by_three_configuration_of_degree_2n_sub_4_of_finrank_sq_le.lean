-- Prove2me | Theorems.hex_cd.hex_0e.Thm_DiazModulus_two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le
-- name    : DiazModulus.two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:12.256859+00:00
-- url     : https://prove2.me/theorems/cd0e36e2-2036-5876-bd35-18aaf5c3108e
-- title:
--   Theorem D: over an algebraically closed field, an n-dimensional space F of polynomials of degree ≤ 2n − 4, n ≥ 6, with dim F² ≤ 3n − 3 has a 2 × 3 configuration
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. Let $k$ be an algebraically closed field, $n \ge 6$, and let $F \subseteq P_{2n-4}$ be a $k$-subspace of dimension $n$ with $\dim F^2 \le 3n - 3$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026). The note works over k = Q̄ and assumes that F has degree exactly 2n − 4 (no common zero, an element of degree 2n − 4); here k is any algebraically closed field and the other case is reduced to degree ≤ 2n − 5. Step 1 uses Sylvester's theorem on Hankel forms (J. J. Sylvester (1851); A. Iarrobino and V. Kanev, Power Sums, Gorenstein Algebras, and Determinantal Loci, Lecture Notes in Mathematics 1721, Springer, 1999, Chapter 1); the curve-theoretic Lemmas G and H behind Corollary T4 are replaced by linear algebra in k[X]/(w). In the note's terms the conclusion is τ(F) ≥ 3, τ(F) the largest dim(F ∩ h⁻¹F) over h ∈ k(X) ∖ k. Proved from DiazModulus.two_by_three_configuration_of_common_root_or_degree_lt, DiazModulus.exists_fixed_scheme_of_not_two_by_three_configuration, DiazModulus.finrank_reflect_comp_add_const_image_eq, DiazModulus.finrank_sq_reflect_comp_add_const_image_eq, DiazModulus.reflect_comp_add_const_image_base_point_free_of_natDegree, DiazModulus.reflect_comp_add_const_image_fixed_scheme, DiazModulus.two_by_three_configuration_of_reflect_comp_add_const_image and DiazModulus.two_by_three_configuration_of_fixed_scheme_of_natDegree_eq. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- **Theorem D.** `k` algebraically closed, `n ≥ 6`, `F ⊆ P_{2n−4}` of dimension `n` with
`dim F² ≤ 3n − 3`: `F` has a configuration. -/
theorem two_by_three_configuration_of_degree_2n_sub_4_of_finrank_sq_le {k : Type*} [Field k] [IsAlgClosed k] (n : ℕ) (hn : 6 ≤ n)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
