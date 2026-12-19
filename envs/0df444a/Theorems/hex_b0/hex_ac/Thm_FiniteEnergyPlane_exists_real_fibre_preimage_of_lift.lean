-- Prove2me | Theorems.hex_b0.hex_ac.Thm_FiniteEnergyPlane_exists_real_fibre_preimage_of_lift
-- name    : FiniteEnergyPlane.exists_real_fibre_preimage_of_lift
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T15:12:09.654476+00:00
-- url     : https://prove2.me/theorems/b0accf19-c764-5ab9-8165-c0631d8b018e
-- title:
--   Real fibres over the unit circle cover a uniform neighbourhood of the zero section
-- statement:
--   Let $E$ be a finite-dimensional real normed space and $e:\mathbb C\to E$ a smooth map that is injective with injective derivatives on the open disk $B_\rho$. Let $c>0$ and let $\Phi:\mathbb C\times\mathbb C\to E$ be smooth near, and have injective derivative at, every point $(e^{2\pi it},b)$ with $t,b\in\mathbb R$, $|b|<c$. Let $g:\mathbb R\times\mathbb R\to\mathbb C$ be continuous with
--   $$g(t,b)\in B_\rho,\qquad \Phi(e^{2\pi it},b)=e(g(t,b))\qquad(|b|<c).$$
--
--   Then for every $s>0$ there is $\kappa>0$ such that for all $t\in\mathbb R$ and $y\in\mathbb C$ with $|y-g(t,0)|<\kappa$ there are $t',b\in\mathbb R$ with
--   $$|t'-t|<s,\qquad |b|<s,\qquad |b|<c,\qquad g(t',b)=y.$$
--
--   Role: identifies boundary values in the parameter disk of an embedded disk with real fibre coordinates of a tubular chart, uniformly along the boundary circle. Used for `FiniteEnergyPlane.exists_graph_param_of_close_graphChart`.
--
--   **Formalization Note** The point $e^{2\pi it}$ is `ccwLoop 1 t`. Smoothness of $\Phi$ near a point is `ContDiffAt ℝ ∞`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Real fibres over the unit circle cover a uniform neighbourhood of the zero section. Let `e : ℂ → E` be smooth, injective and
immersive on the disk `B_ρ`, let `Φ : ℂ × ℂ → E` be smooth with injective derivative at the points `(ccwLoop 1 t, b)`, `b` real with
`|b| < c`, and let `g : ℝ × ℝ → ℂ` be continuous with `g (t, b) ∈ B_ρ` and `Φ (ccwLoop 1 t, b) = e (g (t, b))` for `|b| < c`. For every
`s > 0` there is `κ > 0` such that every point at distance less than `κ` from some `g (t, 0)` equals `g (t', b)` for some real
`t', b` with `|t' - t| < s`, `|b| < s`, `|b| < c`. -/
theorem exists_real_fibre_preimage_of_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : ℂ → E) (ρ : ℝ) (he : ContDiff ℝ ∞ e)
    (hinj : InjOn e (ball 0 ρ)) (himm : ∀ z ∈ ball (0 : ℂ) ρ, Function.Injective (fderiv ℝ e z))
    (c : ℝ) (hc : 0 < c) (Φ : ℂ × ℂ → E)
    (hΦ : ∀ t b : ℝ, |b| < c → ContDiffAt ℝ ∞ Φ (ccwLoop 1 t, (b : ℂ)) ∧
      Function.Injective (fderiv ℝ Φ (ccwLoop 1 t, (b : ℂ))))
    (g : ℝ × ℝ → ℂ) (hg : Continuous g)
    (hgΦ : ∀ t b : ℝ, |b| < c → g (t, b) ∈ ball (0 : ℂ) ρ ∧
      Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) (s : ℝ) (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, ∀ y : ℂ, dist y (g (t, 0)) < κ →
      ∃ t' b : ℝ, |t' - t| < s ∧ |b| < s ∧ |b| < c ∧ g (t', b) = y := by
  sorry

end FiniteEnergyPlane
