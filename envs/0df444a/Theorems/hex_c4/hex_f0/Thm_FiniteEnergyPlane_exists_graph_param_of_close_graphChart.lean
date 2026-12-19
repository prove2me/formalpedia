-- Prove2me | Theorems.hex_c4.hex_f0.Thm_FiniteEnergyPlane_exists_graph_param_of_close_graphChart
-- name    : FiniteEnergyPlane.exists_graph_param_of_close_graphChart
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:51:15.934212+00:00
-- url     : https://prove2.me/theorems/c4f00bd8-2d05-5316-98b3-631a5bb0c8ea
-- title:
--   Maps weighted C¹-close to the zero section of a graph chart over a punctured disk are graphs of small sections
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level and let $e$ embed the disk $B_\rho$ of radius $\rho>1$ into $S$. Let $D$ be the open unit disk, $\Gamma_0\subset D$ finite, $w(z)=\prod_{q\in\Gamma_0}|z-q|$ (`cylWeight Γ₀`), and $u_0$ a smooth map on $\bar D\setminus\Gamma_0$. Let $\Phi:\mathbb C\times\mathbb C\to\mathbb R^4$ be a graph chart of width $c>0$ around $(\Gamma_0,u_0)$ (`IsGraphChart`, definition `FiniteEnergyPlane_GraphChart`), and assume that its fibres over the boundary circle lift continuously to the parameter disk: there is a continuous $g:\mathbb R\times\mathbb R\to\mathbb C$ with $g(t,b)\in B_\rho$ and $\Phi(e^{2\pi it},b)=e(g(t,b))$ for all $t$ and all real $b$ with $|b|<c$. Let $\beta>0$ and $K\in\mathbb R$.
--
--   There is $K'$, and for every $\kappa>0$ there is $\kappa_1>0$, such that the following holds. Let $U$ be smooth on $\bar D\setminus\Gamma_0$ with, on $D\setminus\Gamma_0$,
--   $$\|U-u_0\|\le\kappa_1w^\beta\|u_0\|,\qquad w\|DU-Du_0\|\le\kappa_1w^\beta\|u_0\|,\qquad w^k\|D^kU\|\le K\|u_0\|\quad(k\le3),$$
--   and suppose that $U(e^{2\pi it})=e(c_1(t))$, $u_0(e^{2\pi it})=e(c_0(t))$ with $c_0(t),c_1(t)\in B_\rho$ and $|c_1(t)-c_0(t)|<\kappa_1$ for all $t$. Then there are $v:\mathbb C\to\mathbb C$, smooth on $\mathbb C\setminus\Gamma_0$ and real on the unit circle, and a bijection $\pi$ of $D\setminus\Gamma_0$ onto itself, differentiable with bijective derivative, such that
--   $$U(z)=\Phi(\pi(z),v(\pi(z)))\qquad(z\in D\setminus\Gamma_0)$$
--   and, on $D\setminus\Gamma_0$, $|v|<c$, $|v|\le\kappa w^\beta$, $w\|Dv\|\le\kappa w^\beta$, $w^3\|D^3v\|\le K'$.
--
--   Role: passage from a map near the core of a tubular chart over a punctured disk to a section, with estimates in the cylindrical metric uniform up to the punctures and the boundary. No holomorphicity is assumed. Used in the setting of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999).
--
--   **Formalization Note** $K'$ does not depend on $\kappa$. The map $\pi$ is called `pr`. $D^k$ is `iteratedFDeriv ℝ k` and $w^\beta$ is a real power. `e` is assumed injective only on the open disk `ball 0 ρ` (`IsEmbeddedDisk`), which is why closeness of the loops $c_0,c_1$ and the lift $g$ are separate hypotheses.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Maps close to the zero section of a graph chart are graphs. Let `Φ` be a graph chart of width `c` around
`(Γ₀, u₀)` whose fibres over real `b` on the unit circle lift continuously to the parameter disk, `w = cylWeight Γ₀`,
`β > 0` and `K ∈ ℝ`. There is `K'`, and for every `κ > 0` a `κ₁ > 0`, such that every `U`, smooth on the closed unit disk minus
`Γ₀`, with `‖U - u₀‖` and `w ‖DU - Du₀‖` at most `κ₁ w ^ β ‖u₀‖`, with `w ^ k ‖D^k U‖ ≤ K ‖u₀‖` for `k ≤ 3`, and with boundary
loop in `e(B_ρ)` that is `κ₁`-close to that of `u₀` in the parameter disk, has the form `U z = Φ (pr z, v (pr z))` with `pr` a
bijection of the punctured open disk with bijective derivative and `v` smooth off `Γ₀`, real on the unit circle, with
`‖v‖ < c`, `‖v‖ ≤ κ w ^ β`, `w ‖Dv‖ ≤ κ w ^ β` and `w ^ 3 ‖D³v‖ ≤ K'`. -/
theorem exists_graph_param_of_close_graphChart (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (hu₀ : ContDiffOn ℝ ∞ u₀ (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b)))
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      (∃ c₁ c₀ : ℝ → ℂ, (∀ t, c₁ t ∈ ball (0 : ℂ) ρ ∧ U (ccwLoop 1 t) = e (c₁ t)) ∧
        (∀ t, c₀ t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c₀ t)) ∧
        ∀ t, dist (c₁ t) (c₀ t) < κ₁) →
      ∃ (v : ℂ → ℂ) (pr : ℂ → ℂ), ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
        (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), DifferentiableAt ℝ pr z ∧
          Function.Bijective (fderiv ℝ pr z) ∧ Φ (pr z, v (pr z)) = U z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ < c ∧
          ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' := by
  sorry

end FiniteEnergyPlane
