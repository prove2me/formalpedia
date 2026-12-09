-- Prove2me | Theorems.hex_81.hex_84.Thm_DiazModulus_two_by_three_configuration_of_fixed_scheme_of_natDegree_eq
-- name    : DiazModulus.two_by_three_configuration_of_fixed_scheme_of_natDegree_eq
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:25:19.703561+00:00
-- url     : https://prove2.me/theorems/81840b68-e1c0-506f-a8bd-fb3d832f27c6
-- title:
--   Theorem D, Steps 3–7: if F ⊆ P_{2n−4} has degree 2n − 4, dim F² ≤ 3n − 3 and a fixed scheme w of exact degree ρ, then F has a 2 × 3 configuration
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. A pair $(w, \rho)$ is a *fixed scheme* of $F \subseteq P_m$ if $w \ne 0$, $\deg w \le \rho$, $\rho + 2 \le m$, $wz \in F^2$ for every $z \in P_{2m-\rho}$, and some $k$-linear form vanishing on $F^2$ has Hankel kernel $w \cdot P_{m-\rho}$ on $P_m$. Let $k$ be an algebraically closed field, $n \ge 6$, $m = 2n - 4$, and let $F \subseteq P_m$ have dimension $n$, no common zero in $k$, an element of degree exactly $m$, and $\dim F^2 \le 3n - 3$. If $(w, \rho)$ is a fixed scheme of $F$ with $\deg w = \rho$, then $F$ has a configuration.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Steps 3–7: S = F/f₀ mod w in A = k[X]/(w); S a subalgebra (Step 4); w·P₃ ⊆ F, or S² a subalgebra (Step 5); k[S] of codimension n − 5 (Step 6); n = 6 (Step 7). Corollary T4 is used with linear algebra in k[X]/(w) over any field, instead of glued curves and Riemann–Roch. Proved from DiazModulus.exists_mem_isCoprime_of_forall_exists_eval_ne_zero, DiazModulus.finrank_ratio_mod_add_finrank_mul_mem_eq, DiazModulus.finrank_sq_ratio_mod_add_of_mul_degreeLT_le_sq, DiazModulus.exists_nondegenerate_trace_form_of_hankel_rank_eq_natDegree, DiazModulus.two_mul_finrank_isotropic_le_of_trace_form_nondegenerate, DiazModulus.finrank_adjoinRoot_eq_natDegree, DiazModulus.exists_subalgebra_of_one_mem_of_mul_le, DiazModulus.two_by_three_configuration_of_le_subalgebra_mul, DiazModulus.two_by_three_configuration_of_mul_degreeLT_four_le, DiazModulus.exists_subalgebra_codim_sub_two_of_isotropic_finrank_sq_eq_succ, DiazModulus.exists_quadratic_divisor_pencil_of_finrank_eq_six and DiazModulus.two_by_three_configuration_of_degree_le_eight_of_pencil. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Steps 3–7 after normalisation (`deg w = ρ`, no root at infinity). -/
theorem two_by_three_configuration_of_fixed_scheme_of_natDegree_eq {k : Type*} [Field k] [IsAlgClosed k] (n m : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hb : ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = m))
    (hsq : Module.finrank k ↥(F * F) ≤ 3 * n - 3) (w : k[X]) (ρ : ℕ)
    (hQ : (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z))
    (hdeg : w.natDegree = ρ) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  sorry

end DiazModulus
