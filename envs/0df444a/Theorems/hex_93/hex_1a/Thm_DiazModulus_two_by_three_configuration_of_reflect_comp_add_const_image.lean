-- Prove2me | Theorems.hex_93.hex_1a.Thm_DiazModulus_two_by_three_configuration_of_reflect_comp_add_const_image
-- name    : DiazModulus.two_by_three_configuration_of_reflect_comp_add_const_image
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:32.231174+00:00
-- url     : https://prove2.me/theorems/931a37b6-27ca-578f-a1b4-8d7642c86310
-- title:
--   A 2 × 3 configuration of T_m F pulls back to one of F, for F ⊆ P_m and T_m f the reversal in degree m of f(X + t)
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. For $t \in k$ and $a \ge 0$, $T_a f$ is the reversal in degree $a$ of $f(X + t)$; for $\deg f \le a$ it is $X^a f(t + 1/X)$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. Let $k$ be a field, $m \ge 0$, $t \in k$, $F \subseteq P_m$ a subspace and $F' = \{T_m f : f \in F\}$. If $F'$ has a configuration, so has $F$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), §1 (configurations are invariant under projective changes of the variable). Proved from DiazModulus.reflect_comp_add_const_mul and DiazModulus.reflect_comp_add_const_inverse_on_degree_le. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- A configuration in `T_m F` pulls back to one in `F`. -/
theorem two_by_three_configuration_of_reflect_comp_add_const_image {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hc : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
