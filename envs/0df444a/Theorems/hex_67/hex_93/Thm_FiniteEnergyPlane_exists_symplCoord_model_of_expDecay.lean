-- Prove2me | Theorems.hex_67.hex_93.Thm_FiniteEnergyPlane_exists_symplCoord_model_of_expDecay
-- name    : FiniteEnergyPlane.exists_symplCoord_model_of_expDecay
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T06:50:34.239683+00:00
-- url     : https://prove2.me/theorems/67939a31-56e1-5290-94ab-00cb0ff72f4a
-- title:
--   A linear family over a cylindrical end: cylindrical model and nondegeneracy in symplectization coordinates
-- statement:
--   Let $H$ define a strictly star-shaped level $S=H^{-1}(1)\subset\mathbb R^4$, and let $\Sigma(y)=(a(y),\mathrm{proj}_H(y))\in\mathbb R\times\mathbb R^4$ be the symplectization coordinates of $y\ne0$, so $y=e^{2a(y)}\mathrm{proj}_H(y)$ (`symplCoord H`). Let $T,b>0$ and $d\in\mathbb R$. Let $x:\mathbb R\to\mathbb R^4$ and $M:\mathbb R\to L_{\mathbb R}(\mathbb C,\mathbb R^4)$ be smooth and $1$-periodic, such that for every $t$, $p\,x(t)+q\,x'(t)+M(t)\beta=0$ with $p,q\in\mathbb R$, $\beta\in\mathbb C$ implies $p=q=0$, $\beta=0$. Let $\alpha(s,t)\in\mathbb R$, $W(s,t)\in\mathbb R^4$, $L(s,t)\in L_{\mathbb R}(\mathbb C,\mathbb R^4)$ be such that $\alpha$, $W-x(t)$ and $L-M(t)$ decay like $e^{-bs}$ in $C^\infty$. Decay on the end means: $f(s,t)$ is smooth for large $s$ and for every $m$ there are $C,s_1$ with $\|D^mf(s,t)\|\le Ce^{-bs}$ for $s\ge s_1$ and all $t$ (`ExpDecayCInfty f b`). Put
--   $$Y(s,t,\beta)=e^{2\alpha(s,t)}W(s,t)+L(s,t)\beta,\qquad F(s,t,\beta)=e^{2(d-Ts)}\,Y(s,t,\beta).$$
--   Then there are $c>0$ and a smooth $\Psi_0:\mathbb R\times\mathbb C\to\mathbb R\times\mathbb R^4$, $1$-periodic in $t$, such that
--
--   * $(s,t,\beta)\mapsto(-Ts,0)+\Psi_0(t,\beta)$ has injective derivative at $(0,t,\beta)$ for all $t$ and $|\beta|\le c$;
--   * for every $k$, the $k$-th derivative of $\Sigma(F(s,t,\beta))-\bigl((-Ts,0)+\Psi_0(t,\beta)\bigr)$ tends to $0$ as $s\to\infty$, uniformly in $t\in\mathbb R$ and $|\beta|<c$;
--   * for $s$ large, all $t$ and $|\beta|<c$: $Y(s,t,\beta)\neq0$ and $DF(s,t,\beta)$ is injective.
--
--   Role: the cylindrical model of a tube around a negative end of a curve in the symplectization. Used for graph charts around punctured disks in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note**: the loop $x$ is arbitrary (it need not lie on $S$). $F\ne0$ is equivalent to $Y\neq0$. $\mathbb R^4$ is `V 1`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `x` be a smooth `1`-periodic loop in `ℝ⁴` and `M(t) : ℂ → ℝ⁴` a smooth `1`-periodic family of
real-linear maps such that `x(t)`, `x'(t)` and `M(t)` are linearly independent
(`p x + q x' + M β = 0` only for `p = q = 0`, `β = 0`). Let `α(s, t)`, `W(s, t) - x(t)` and
`L(s, t) - M(t)` decay like `e^{-bs}` in `C^∞`, and put
`F(s, t, β) = e^{2(d - Ts)} (e^{2α(s, t)} W(s, t) + L(s, t) β)`. Then for some `c > 0` and some smooth
`Ψ₀(t, β)`, `1`-periodic in `t`: the map `(s, t, β) ↦ (-Ts, 0) + Ψ₀(t, β)` has injective derivative for
`|β| ≤ c`; `symplCoord H ∘ F` minus this map tends to `0` in `C^∞` as `s → ∞`, uniformly in `t` and
`|β| < c`; and for large `s` and `|β| < c`, `F ≠ 0` (stated for the second factor) and `DF` is
injective. -/
theorem exists_symplCoord_model_of_expDecay (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (T d b : ℝ) (hT : 0 < T) (hb : 0 < b) (x : ℝ → V 1) (hx : ContDiff ℝ ∞ x)
    (hxp : Function.Periodic x 1) (M : ℝ → ℂ →L[ℝ] V 1) (hM : ContDiff ℝ ∞ M)
    (hMp : Function.Periodic M 1)
    (hind : ∀ (t p q : ℝ) (β : ℂ), p • x t + q • deriv x t + M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0)
    (α : ℝ × ℝ → ℝ) (W : ℝ × ℝ → V 1) (L : ℝ × ℝ → ℂ →L[ℝ] V 1)
    (hα : ExpDecayCInfty α b) (hW : ExpDecayCInfty (fun p : ℝ × ℝ => W p - x p.2) b)
    (hL : ExpDecayCInfty (fun p : ℝ × ℝ => L p - M p.2) b) :
    ∃ (c : ℝ) (Ψ₀ : ℝ × ℂ → ℝ × V 1), 0 < c ∧ ContDiff ℝ ∞ Ψ₀ ∧
      (∀ t : ℝ, ∀ β : ℂ, Ψ₀ (t + 1, β) = Ψ₀ (t, β)) ∧
      (∀ t : ℝ, ∀ β ∈ closedBall (0 : ℂ) c,
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ =>
          ((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1)) (0, t, β))) ∧
      (∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ =>
          symplCoord H (Real.exp (2 * (d - T * q.1)) •
            (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) -
            (((-(T * q.1), (0 : V 1)) + Ψ₀ (q.2.1, q.2.2) : ℝ × V 1))) (s, t, β)‖ < ε) ∧
      ∃ S : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ β ∈ ball (0 : ℂ) c,
        Real.exp (2 * α (s, t)) • W (s, t) + L (s, t) β ≠ 0 ∧
        Function.Injective (fderiv ℝ (fun q : ℝ × ℝ × ℂ => Real.exp (2 * (d - T * q.1)) •
          (Real.exp (2 * α (q.1, q.2.1)) • W (q.1, q.2.1) + L (q.1, q.2.1) q.2.2)) (s, t, β)) := by
  sorry

end FiniteEnergyPlane
