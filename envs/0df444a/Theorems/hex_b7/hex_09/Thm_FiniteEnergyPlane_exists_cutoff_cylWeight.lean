-- Prove2me | Theorems.hex_b7.hex_09.Thm_FiniteEnergyPlane_exists_cutoff_cylWeight
-- name    : FiniteEnergyPlane.exists_cutoff_cylWeight
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:27:02.095313+00:00
-- url     : https://prove2.me/theorems/b709f8d2-e6b3-59d9-affe-1e9db83d1bc1
-- title:
--   Cutoffs at the punctures of a punctured disk with bounded weighted derivative
-- statement:
--   Let $\Gamma_0 \subset \mathbb{C}$ be a finite set and let $w(z) = \prod_{p \in \Gamma_0} |z - p|$ be the cylindrical weight of the graph-chart setting (definition `FiniteEnergyPlane.cylWeight`). There are functions $\chi_k : \mathbb{C} \to \mathbb{R}$, $k \in \mathbb{N}$, and a constant $C$ such that
--
--   1. every $\chi_k$ is $C^\infty$ and $0 \le \chi_k \le 1$;
--   2. every $\chi_k$ vanishes on a neighbourhood of $\Gamma_0$: there is $r > 0$ with $\chi_k(z) = 0$ whenever $|z - p| < r$ for some $p \in \Gamma_0$;
--   3. for every $z \notin \Gamma_0$, for all sufficiently large $k$ the function $\chi_k$ is identically $1$ on a neighbourhood of $z$;
--   4. $w(z)\,\|D\chi_k(z)\| \le C$ for all $k$ and all $z$ in the open unit disk $D$.
--
--   So the $\chi_k$ exhaust $\mathbb{C} \setminus \Gamma_0$, while their derivatives stay bounded in the cylindrical metric $w^{-2}|dz|^2$ of the punctured disk, uniformly in $k$. This is the standard device for approximating maps on the punctured disk by maps vanishing near the punctures in the weighted ($w^{-2}\,dA$) Sobolev spaces.
--
--   **Formalization Note.** $D$ is `ball (0 : ℂ) 1`, $w$ is `cylWeight Γ₀` from `Definitions/Def_FiniteEnergyPlane_GraphChart.lean` (bec3fd19), $D\chi_k$ is `fderiv ℝ (χ k)`, and item 3 is `∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1`. No restriction on the position of $\Gamma_0$ is needed; for $\Gamma_0 = \emptyset$ the weight is $1$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (cylindrical Sobolev spaces on the punctured disk)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- **Cutoffs at the punctures with bounded weighted derivative.** For a finite set `Γ₀ ⊂ ℂ` there
are smooth functions `χ k : ℂ → ℝ` (`k : ℕ`) with values in `[0, 1]`, each vanishing on a
neighbourhood of `Γ₀`, such that at every `z ∉ Γ₀` eventually `χ k = 1` near `z`, and such that
`cylWeight Γ₀ z * ‖Dχ k z‖` is bounded on the open unit disk uniformly in `k`. -/
theorem exists_cutoff_cylWeight (Γ₀ : Finset ℂ) :
    ∃ (χ : ℕ → ℂ → ℝ) (C : ℝ),
      (∀ k, ContDiff ℝ ∞ (χ k)) ∧ (∀ k z, 0 ≤ χ k z ∧ χ k z ≤ 1) ∧
      (∀ k, ∃ r > 0, ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < r) → χ k z = 0) ∧
      (∀ z : ℂ, z ∉ Γ₀ → ∀ᶠ k in atTop, χ k =ᶠ[𝓝 z] fun _ => 1) ∧
      ∀ k, ∀ z ∈ ball (0 : ℂ) 1, cylWeight Γ₀ z * ‖fderiv ℝ (χ k) z‖ ≤ C := by
  sorry

end FiniteEnergyPlane
