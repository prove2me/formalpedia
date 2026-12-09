-- Prove2me | Theorems.hex_98.hex_d9.Thm_DiazModulus_two_by_three_configuration_of_le_subalgebra_mul
-- name    : DiazModulus.two_by_three_configuration_of_le_subalgebra_mul
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:22.978944+00:00
-- url     : https://prove2.me/theorems/98d9f0df-257b-5223-aea1-12f5326c6b7a
-- title:
--   Corollary T4 in degree 2n − 4, over any field: if F ⊆ P_{2n−4}, dim F = n ≥ 6, has F/f₀ mod w in a subalgebra of codimension ≥ 2, F has a 2 × 3 configuration
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. For $w \ne 0$, $A = k[X]/(w)$ and $\bar u$ is the class of $u \in k[X]$. Let $k$ be a field, $n \ge 6$, $w$ nonzero with $\deg w \le 2n - 3$, $f_0$ coprime to $w$, $B \subseteq A$ a $k$-subalgebra with $\dim A = \dim B + p$ and $p \ge 2$, and $F \subseteq P_{2n-4}$ a subspace of dimension $n$ such that for every $f \in F$ there is $b \in B$ with $\bar f = b \bar f_0$. Then $F$ has a configuration.
-- source:
--   Corollary T4 of Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026) in degree m = 2n − 4, with linear algebra in k[X]/(w) over any field, instead of glued curves and Riemann–Roch. Proved from DiazModulus.exists_pencil_finrank_ker_ge_of_le_subalgebra_mul and DiazModulus.two_by_three_configuration_of_pencil_kernel. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Corollary T4 in degree `m = 2n − 4`: a configuration. Stated with `F ⊆ P_m` and
`F/f₀ mod w ⊆ B` (that is, `F ⊆ N`). -/
theorem two_by_three_configuration_of_le_subalgebra_mul {k : Type*} [Field k] (n : ℕ) (hn : 6 ≤ n) (w f₀ : k[X]) (hw : w ≠ 0)
    (hρ : w.natDegree ≤ 2 * n - 3) (hf₀ : IsCoprime f₀ w) (B : Subalgebra k (AdjoinRoot w))
    (p : ℕ) (hp : Module.finrank k (AdjoinRoot w) = Module.finrank k B + p) (hp2 : 2 ≤ p)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hFB : ∀ f ∈ F, ∃ b ∈ B, AdjoinRoot.mk w f = b * AdjoinRoot.mk w f₀) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
