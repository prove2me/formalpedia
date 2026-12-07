-- Prove2me | Theorems.hex_4d.hex_c3.Thm_FiniteEnergyPlane_exists_chart_dbar_iteratedFDeriv_le
-- name    : FiniteEnergyPlane.exists_chart_dbar_iteratedFDeriv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:50:26.830632+00:00
-- url     : https://prove2.me/theorems/4dc3b355-603a-5f43-bb63-e75776553134
-- title:
--   Uniform derivative bounds for the Cauchy-Riemann operator of J-tilde in a chart
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $J_0$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and for such a $J$ let $\tilde J$ be the induced almost complex structure on $\mathbb{R}^4\setminus\{0\}$. Let $r>0$ and let $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ be smooth on $\bar D\times B_r(0)$, $\bar D$ the closed unit disk, with $\Phi(z,0)\neq0$ for $z\in\bar D$. For a compatible $J$ put
--   $$f_J(z,(v,P))=D\Phi(z,v)(1,P1)+\tilde J(\Phi(z,v))\,D\Phi(z,v)(i,Pi),\qquad (v,P)\in\mathbb{R}^4\times\operatorname{Hom}_{\mathbb{R}}(\mathbb{C},\mathbb{R}^4).$$
--   Then there are $0<\rho\le r$ and $M$ such that $\Phi(z,v)\neq0$ for $z\in\bar D$, $\|v\|<\rho$, and such that for every $\varepsilon\le1$ and every smooth compatible $J$ whose difference $J-J_0$ has all derivatives of order $\le3$ bounded by $\varepsilon$ on $S$, on $\Omega=D\times B(0,\rho)$ ($D$ the open unit disk, $B(0,\rho)$ the ball in $\mathbb{R}^4\times\operatorname{Hom}_{\mathbb{R}}(\mathbb{C},\mathbb{R}^4)$):
--   * $f_J$ is $C^3$ on $\Omega$ and all its derivatives of order $\le3$ are bounded by $M$ there;
--   * all derivatives of $f_J-f_{J_0}$ of order $\le2$ are bounded by $M\varepsilon$ on $\Omega$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates` (estimates for the Cauchy–Riemann operator of $\tilde J$ in a chart around an embedded holomorphic disk); it gives the bounds on the chart expression of the Cauchy–Riemann operator, uniformly in $J$.
--
--   **Formalization Note**: $\mathbb{R}^4$ is `V 1`, $\tilde J$ is `Jtilde H J`, compatibility is `IsCompatibleXiStructure H J`, the closeness is `IsXiClose H 3 ε J J₀`, and strict star-shapedness is `IsStrictlyStarShapedLevel H`. $f_J$ is given as a family `f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1` with the displayed formula (hypothesis `hf`, with `fderiv ℝ Φ`), $\Omega$ is `ball (0 : ℂ) 1 ×ˢ ball 0 ρ`, and the derivatives are `iteratedFDeriv ℝ m`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), Lemma 3.5

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.FDeriv.Prod

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Uniform derivative bounds for `∂̄_{J̃}` in a chart. Let `S = H⁻¹(1)` be strictly star-shaped, `J₀` a
compatible complex structure on `ξ`, and `Φ : ℂ × V 1 → V 1` smooth on `D̄ × B(0, r)` with `Φ (z, 0) ≠ 0`
for `z ∈ D̄`. For a complex structure `J` write
`f_J (z, (v, P)) = DΦ(z, v)(1, P 1) + J̃(Φ(z, v)) DΦ(z, v)(i, P i)` on `ℂ × (V 1 × (ℂ →L[ℝ] V 1))`.
There are `0 < ρ ≤ r` and `M` such that `Φ (z, v) ≠ 0` for `z ∈ D̄`, `‖v‖ < ρ`, and for every `ε ≤ 1`
and every compatible `J` that is `ε`-close to `J₀` in `C³`, on `Ω = D × B(0, ρ)` the map `f_J` is `C³`
with all derivatives of order `≤ 3` bounded by `M`, and the derivatives of `f_J - f_{J₀}` of order `≤ 2`
are bounded by `M ε`. -/
theorem exists_chart_dbar_iteratedFDeriv_le (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J₀ : V 1 → V 1 →L[ℝ] V 1) (hJ₀ : IsCompatibleXiStructure H J₀) (r : ℝ) (hr : 0 < r)
    (Φ : ℂ × V 1 → V 1) (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0)
    (f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1)
    (hf : ∀ J x, f J x = fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      Jtilde H J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I))) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ v : V 1, ‖v‖ < ρ → Φ (z, v) ≠ 0) ∧
      ∀ ε : ℝ, ε ≤ 1 → ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J →
        IsXiClose H 3 ε J J₀ →
        ContDiffOn ℝ 3 (f J) (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ) ∧
        ∀ x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ,
          (∀ m ≤ 3, ‖iteratedFDeriv ℝ m (f J) x‖ ≤ M) ∧
          ∀ m ≤ 2, ‖iteratedFDeriv ℝ m (fun y => f J y - f J₀ y) x‖ ≤ M * ε := by
  sorry

end FiniteEnergyPlane
