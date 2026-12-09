-- Prove2me | Theorems.hex_78.hex_cf.Thm_DiazModulus_two_by_three_configuration_of_degree_add_five_le_two_mul_finrank
-- name    : DiazModulus.two_by_three_configuration_of_degree_add_five_le_two_mul_finrank
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:14.206516+00:00
-- url     : https://prove2.me/theorems/78cf0a96-684f-5eaa-bd02-3266ca19748d
-- title:
--   A subspace F ⊆ P_m of dimension n with m + 5 ≤ 2n has a 2 × 3 configuration, through the pencil (1, X)
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. Let $k$ be a field, $n, m \ge 0$ with $m + 5 \le 2n$, and $F \subseteq P_m$ a subspace of dimension $n$. Then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1 (a space of degree ≤ 2n − 5 has a configuration). Proved from DiazModulus.two_by_three_configuration_of_pencil_kernel. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Setting of Theorem D: a space of dimension `n` and degree `≤ m` with `m ≤ 2n − 5` has a configuration
(pencil `(1, X)`, `Z = {z ∈ F ∩ P_{m−1} : Xz ∈ F}` of dimension `≥ 2n − m − 2 ≥ 3`). -/
theorem two_by_three_configuration_of_degree_add_five_le_two_mul_finrank {k : Type*} [Field k] (n m : ℕ) (F : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n) (hm : m + 5 ≤ 2 * n) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
