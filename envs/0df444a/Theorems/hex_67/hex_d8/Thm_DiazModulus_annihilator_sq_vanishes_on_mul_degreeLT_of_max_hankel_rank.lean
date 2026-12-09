-- Prove2me | Theorems.hex_67.hex_d8.Thm_DiazModulus_annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank
-- name    : DiazModulus.annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank
-- status  : Proved
-- author  : @carlok
-- created : 2026-12-09T13:23:34.101547+00:00
-- url     : https://prove2.me/theorems/67d83c18-4edc-5a5d-835f-7a4a28d811f8
-- title:
--   Theorem D, Step 3: without a configuration, if ψ₀ ⊥ F² has maximal Hankel rank and kernel w·P_{m−ρ}, every ψ ⊥ F² vanishes on w·P_{2m−ρ}
-- statement:
--   For $j \ge 0$, $P_j$ is the space of polynomials of degree at most $j$. A *configuration* in a subspace $F \subseteq k[X]$ consists of linearly independent $x_1, x_2 \in k[X]$ and linearly independent $y_1, y_2, y_3 \in k[X]$ with $x_i y_j \in F$ for all $i, j$. $F^2$ is the span of the products $fg$ with $f, g \in F$. The *Hankel kernel* on $P_m$ of a $k$-linear form $\psi : k[X] \to k$ is $\{f \in P_m : \psi(fg) = 0 \text{ for all } g \in P_m\}$. Let $k$ be an infinite field, $n \ge 6$, $m = 2n - 4$, $\rho \le m$, and let $F \subseteq P_m$ be a subspace of dimension $n$ with no configuration. Let $\psi_0$ be a $k$-linear form vanishing on $F^2$ whose Hankel kernel on $P_m$ has the least dimension among the Hankel kernels of all linear forms vanishing on $F^2$, and suppose that this kernel is $w \cdot P_{m-\rho}$ with $w \ne 0$. Then every $k$-linear form vanishing on $F^2$ vanishes on $w \cdot P_{2m-\rho}$.
-- source:
--   Theorem D (degree 2n − 4) of C. Perassi, research note on configurations in spaces of polynomials (2026), Step 3 (the forms of maximal rank are dense in (F²)^⊥ and share one w), with Sylvester's theorem on Hankel forms (J. J. Sylvester (1851); A. Iarrobino and V. Kanev, Power Sums, Gorenstein Algebras, and Determinantal Loci, Lecture Notes in Mathematics 1721, Springer, 1999, Chapter 1); density is replaced by the line ψ₀ + tψ over an infinite field. Proved from DiazModulus.sylvester_hankel_kernel, DiazModulus.finite_setOf_hankel_ker_finrank_lt_along_line and DiazModulus.hankel_ker_generators_dependent_of_not_two_by_three_configuration. Formal proof: Diaz modulus mission, 9 December 2026 (C. Perassi).

import Mathlib

open Polynomial

namespace DiazModulus

/-- Step 3: if `ψ₀ ∈ (F²)^⊥` has maximal Hankel rank `ρ` with kernel `w·P_{m−ρ}`, then every
`ψ ∈ (F²)^⊥` vanishes on `w·P_{2m−ρ}` (uses `sylvester_hankel_kernel`, `finite_setOf_hankel_ker_finrank_lt_along_line`, `hankel_ker_generators_dependent_of_not_two_by_three_configuration`). -/
theorem annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank {k : Type*} [Field k] [Infinite k] (n m ρ : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₀ : k[X] →ₗ[k] k) (h₀ : ∀ f ∈ F * F, ψ₀ f = 0)
    (hmax : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) ≤ Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))))
    (w : k[X]) (hw : w ≠ 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₀ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) :
    ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      ∀ z ∈ degreeLT k (2 * m + 1 - ρ), ψ (w * z) = 0 := by
  sorry

end DiazModulus
