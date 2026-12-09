-- Prove2me | Theorems.hex_7a.hex_8d.Thm_DiazModulus_exists_fixed_scheme_of_not_two_by_three_configuration
-- name    : DiazModulus.exists_fixed_scheme_of_not_two_by_three_configuration
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:44.671419+00:00
-- url     : https://prove2.me/theorems/7a8d978b-2de6-5359-b677-7660590881c7
-- title:
--   Theorem D, Steps 1–3: if F ⊆ P_{2n−4}, dim F = n ≥ 6, dim F² ≤ 3n − 3, has no configuration, a Hankel kernel generator w of a form vanishing on F² has w·P_{2m−ρ} ⊆ F²
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. Let $k$ be an infinite field, $n \ge 6$, $m = 2n - 4$, and let $F \subseteq P_m$ be a subspace of dimension $n$ with $\dim F^2 \le 3n - 3$ and no configuration. Then there are $w \in k[X]$ and $\rho \ge 0$ with $w \ne 0$, $\deg w \le \rho$, $\rho + 2 \le m$, $wz \in F^2$ for every $z \in P_{2m-\rho}$, and a $k$-linear form $\psi$ vanishing on $F^2$ whose Hankel kernel on $P_m$ is $w \cdot P_{m-\rho}$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Steps 1–3 (kernels, two kernels, a fixed scheme), with Sylvester's theorem on Hankel forms (J. J. Sylvester (1851); A. Iarrobino and V. Kanev, Power Sums, Gorenstein Algebras, and Determinantal Loci, Lecture Notes in Mathematics 1721, Springer, 1999, Chapter 1). The density of the forms of maximal rank is replaced by an argument along lines ψ₀ + tψ over an infinite field; the change of variable that gives w the exact degree ρ is a separate step. Proved from DiazModulus.sylvester_hankel_kernel, DiazModulus.two_mul_finrank_le_finrank_inf_hankel_ker_add_of_isotropic, DiazModulus.annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank and DiazModulus.mem_of_forall_dual_apply_eq_zero. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Steps 1–3: without a configuration, `F` has a fixed scheme `w` (output `Q(F, w, ρ)`). -/
theorem exists_fixed_scheme_of_not_two_by_three_configuration {k : Type*} [Field k] [Infinite k] (n m : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F) :
    ∃ (w : k[X]) (ρ : ℕ), (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) := by
  sorry

end DiazModulus
