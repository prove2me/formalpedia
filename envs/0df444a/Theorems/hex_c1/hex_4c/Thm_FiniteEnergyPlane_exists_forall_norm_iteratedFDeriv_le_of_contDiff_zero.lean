-- Prove2me | Theorems.hex_c1.hex_4c.Thm_FiniteEnergyPlane_exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero
-- name    : FiniteEnergyPlane.exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-12T10:58:04.674483+00:00
-- url     : https://prove2.me/theorems/c14c0037-806e-574c-bdf3-1e62efa8f45a
-- title:
--   A smooth family vanishing at the zero parameter is C^k-small on compact sets for small parameters
-- statement:
--   Let $\Lambda,E,G$ be real normed spaces, $K\subset E$ compact, and $F:\Lambda\times E\to G$ a $C^\infty$ map with $F(0,y)=0$ for all $y\in E$. Then for every $k\in\mathbb{N}$ and $\eta>0$ there is $r>0$ such that
--   $$\|D^m_y F(p,y)\|\le\eta\qquad\text{for all } p\in\Lambda,\ \|p\|<r,\ m\le k,\ y\in K,$$
--   where $D^m_y$ denotes the $m$-th derivative of $y\mapsto F(p,y)$.
--
--   This is the statement that a smooth parameter family of maps converges to its value at $p=0$ in every $C^k(K)$ norm, used to show that perturbations of a structure tend to it in $C^\infty$ on a compact hypersurface.
--
--   **Formalization Note.** $D^m_y F(p,y)$ is `iteratedFDeriv ℝ m (fun y => F (p, y)) y`, with the operator norm on continuous multilinear maps. No finite-dimensionality is assumed.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations III: Fredholm theory, Topics in Nonlinear Analysis (1999), Section 11 (parameter families of almost complex structures)

import Mathlib

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- A jointly smooth family `F (p, ·)` that vanishes identically at the parameter `p = 0` is small in
every `C^k` norm on a compact set `K` for all small parameters: for every `k` and `η > 0` there is
`r > 0` such that `‖D^m_y F (p, y)‖ ≤ η` for `‖p‖ < r`, `m ≤ k` and `y ∈ K`. -/
theorem exists_forall_norm_iteratedFDeriv_le_of_contDiff_zero {Λ E G : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (F : Λ × E → G) (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ y, F (0, y) = 0) (K : Set E) (hK : IsCompact K) (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ r > 0, ∀ p : Λ, ‖p‖ < r → ∀ m ≤ k, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => F (p, y)) y‖ ≤ η := by
  sorry

end FiniteEnergyPlane
