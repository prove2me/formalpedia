-- Prove2me | Theorems.hex_4f.hex_43.Thm_FiniteEnergyPlane_graphDbarMap_zero_of_isJHolomorphicOn
-- name    : FiniteEnergyPlane.graphDbarMap_zero_of_isJHolomorphicOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-13T21:16:02.368141+00:00
-- url     : https://prove2.me/theorems/4f43ac81-fce2-5843-b11b-73f2dbb557be
-- title:
--   The graph Cauchy--Riemann map vanishes on the zero jet when the zero section of the chart is pseudoholomorphic
-- statement:
--   Let $\Gamma_0\subset\mathbb{C}$ be finite, $D^*=\{|z|<1\}\setminus\Gamma_0$, $\Phi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and $\tilde J:\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ any field of linear maps. We use the objects of the definition `FiniteEnergyPlane_GraphChart`: the weight $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, the measure $w^{-2}\,dA$ on the open unit disk, the spaces of weighted $L^4$ 2-jets and 1-jets, and the *graph Cauchy–Riemann map* $\mathcal G_{\Phi,\tilde J}$ from 2-jets to 1-jets, which sends the jet $x$ of $v$ to the weighted 1-jet of $z\mapsto w(z)\,G_{\Phi,\tilde J}(z,v(z),Dv(z))$, computed pointwise from $x$ by the chain rule. Here
--   $$G_{\Phi,\tilde J}(z,b,P)=y_2-P\,y_1,\qquad y=D^{-1}\tilde J(\Phi(z,b))\,D\,(1,P1),\quad D=D\Phi(z,b),$$
--   is the fibre defect of the graph of $v$.
--
--   Suppose that there is $u_0:\mathbb{C}\to\mathbb{R}^4$ such that for every $z\in D^*$:
--   - $\Phi$ is differentiable at $(z,0)$ and $D\Phi(z,0)$ is bijective;
--   - $\Phi(z,0)=u_0(z)$;
--   - $\tilde J(u_0(z))^2=-1$;
--   - $u_0$ is $\tilde J$-holomorphic at $z$: $\partial_su_0+\tilde J(u_0)\,\partial_tu_0=0$.
--
--   Then
--   $$\mathcal G_{\Phi,\tilde J}(0)=0 .$$
--
--   Role: the base disk is a zero of the graph Cauchy–Riemann operator of `FiniteEnergyPlane.graphDbarOp_contDiffOn_puncturedDisk` (Hofer–Wysocki–Zehnder (1999), Theorem 1.15); usable for any chart whose zero section is pseudoholomorphic.
--
--   **Formalization Note** The map is `graphDbarMap Φ Jt Γ₀`, applied to `0 : CylJet2 Γ₀`; the zero on the right is `0 : CylJet1 Γ₀`. Holomorphicity is `JHolomorphic.IsJHolomorphicOn Jt (ball 0 1 \ Γ₀) u₀` and $\tilde J^2=-1$ is `(Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1)`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model: chart $\Phi:\dot D\times B\to\mathbb{R}\times M$, graphs $v$, section $H(\tilde J,v)$, equations (86)-(91))

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric

/-- The graph Cauchy–Riemann map of a chart `Φ : ℂ × ℂ → V 1` for a field `Jt` vanishes on the
zero jet when, on the punctured open unit disk `ball 0 1 \ Γ₀`, the zero section `z ↦ Φ (z, 0)` is
a `Jt`-holomorphic map `u₀`, `Φ` is differentiable with bijective derivative along it, and
`Jt (u₀ z)` squares to `-1`. -/
theorem graphDbarMap_zero_of_isJHolomorphicOn (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1)
    (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hΦ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      DifferentiableAt ℝ Φ (z, 0) ∧ Function.Bijective (fderiv ℝ Φ (z, 0)))
    (hΦ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Φ (z, 0) = u₀ z)
    (hJ : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      (Jt (u₀ z)).comp (Jt (u₀ z)) = -ContinuousLinearMap.id ℝ (V 1))
    (hu : JHolomorphic.IsJHolomorphicOn Jt (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) u₀) :
    graphDbarMap Φ Jt Γ₀ 0 = 0 := by
  sorry

end FiniteEnergyPlane
