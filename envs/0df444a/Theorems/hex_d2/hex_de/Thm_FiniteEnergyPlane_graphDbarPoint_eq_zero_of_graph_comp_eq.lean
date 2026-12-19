-- Prove2me | Theorems.hex_d2.hex_de.Thm_FiniteEnergyPlane_graphDbarPoint_eq_zero_of_graph_comp_eq
-- name    : FiniteEnergyPlane.graphDbarPoint_eq_zero_of_graph_comp_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:47:30.601379+00:00
-- url     : https://prove2.me/theorems/d2de210e-34cb-531f-b1cb-a69c30701860
-- title:
--   Vanishing of the fibre defect for a graph whose reparametrization has J-invariant tangent planes
-- statement:
--   Let $\Phi:\mathbb C\times\mathbb C\to\mathbb R^4$, $\tilde J:\mathbb R^4\to\mathrm{End}(\mathbb R^4)$, $U:\mathbb C\to\mathbb R^4$ and $v,\pi:\mathbb C\to\mathbb C$ be maps and $z\in\mathbb C$. Suppose that $\pi$ is differentiable at $z$ with bijective derivative, $v$ is differentiable at $\pi(z)$, $\Phi$ is differentiable at $(\pi(z),v(\pi(z)))$ with bijective derivative, and $\Phi(\pi(x),v(\pi(x)))=U(x)$ for $x$ near $z$. If the range of $DU(z)$ is invariant under $\tilde J(U(z))$, then the fibre defect of the definition `FiniteEnergyPlane_GraphChart` vanishes:
--   $$G_{\Phi,\tilde J}\bigl(\pi(z),v(\pi(z)),Dv(\pi(z))\bigr)=0 .$$
--
--   Role: the pointwise link between the fibre defect of a section and the invariance of the tangent planes of any map parametrizing its graph. $\tilde J$ is arbitrary: $\tilde J^2=-1$ is not used.
--
--   **Formalization Note** The fibre defect is `graphDbarPoint Φ Jt`, the derivative of $v$ enters as `iteratedFDeriv ℝ 1 v (pr z)`, and $\pi$ is called `pr`. Invariance is stated as: for every $a$ there is $a'$ with $\tilde J(U(z))DU(z)a=DU(z)a'$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- A graph that parametrizes a map with `Jt`-invariant tangent planes has zero fibre defect: if
`Φ (pr x, v (pr x)) = U x` near `z`, the derivatives of `pr` at `z` and of `Φ` at `(pr z, v (pr z))` are bijective, and the
range of `DU(z)` is invariant under `Jt (U z)`, then `graphDbarPoint Φ Jt` vanishes at `(pr z, v (pr z), Dv (pr z))`. -/
theorem graphDbarPoint_eq_zero_of_graph_comp_eq (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (U : ℂ → V 1) (v pr : ℂ → ℂ) (z : ℂ) (hpr : DifferentiableAt ℝ pr z)
    (hprb : Function.Bijective (fderiv ℝ pr z)) (hv : DifferentiableAt ℝ v (pr z))
    (hΦ : DifferentiableAt ℝ Φ (pr z, v (pr z)))
    (hΦb : Function.Bijective (fderiv ℝ Φ (pr z, v (pr z))))
    (hU : ∀ᶠ x in 𝓝 z, Φ (pr x, v (pr x)) = U x)
    (hinv : ∀ a : ℂ, ∃ a' : ℂ, Jt (U z) (fderiv ℝ U z a) = fderiv ℝ U z a') :
    graphDbarPoint Φ Jt (pr z, v (pr z), iteratedFDeriv ℝ 1 v (pr z)) = 0 := by
  sorry

end FiniteEnergyPlane
