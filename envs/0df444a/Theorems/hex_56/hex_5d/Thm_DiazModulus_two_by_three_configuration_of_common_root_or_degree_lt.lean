-- Prove2me | Theorems.hex_56.hex_5d.Thm_DiazModulus_two_by_three_configuration_of_common_root_or_degree_lt
-- name    : DiazModulus.two_by_three_configuration_of_common_root_or_degree_lt
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:08.847637+00:00
-- url     : https://prove2.me/theorems/565d0f4c-b75a-54fd-9ca3-8b1c9f86f2a7
-- title:
--   Theorem D, reduction: if F ⊆ P_{2n−4} of dimension n ≥ 6 has a common zero or no element of degree exactly 2n − 4, then F has a 2 × 3 configuration
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. Let $k$ be a field, $n \ge 6$, and $F \subseteq P_{2n-4}$ a subspace of dimension $n$. Suppose that all elements of $F$ vanish at some $x \in k$, or that no element of $F$ has degree exactly $2n - 4$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1: every space is uF′ with F′ of degree m, and a space of degree ≤ 2n − 5 has a configuration. Proved from DiazModulus.two_by_three_configuration_of_degree_add_five_le_two_mul_finrank and DiazModulus.two_by_three_configuration_of_mul_common_factor. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- If `F ⊆ P_{2n−4}` (dim `n ≥ 6`) has a common zero in `k` or no element of exact degree
`2n − 4`, then `F` has a configuration (divide out, then `two_by_three_configuration_of_degree_add_five_le_two_mul_finrank`). -/
theorem two_by_three_configuration_of_common_root_or_degree_lt {k : Type*} [Field k] (n : ℕ) (hn : 6 ≤ n) (F : Submodule k k[X])
    (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hbad : ¬ ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = (2 * n - 4))) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
