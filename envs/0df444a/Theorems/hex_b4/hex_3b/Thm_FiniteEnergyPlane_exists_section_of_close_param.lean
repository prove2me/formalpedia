-- Prove2me | Theorems.hex_b4.hex_3b.Thm_FiniteEnergyPlane_exists_section_of_close_param
-- name    : FiniteEnergyPlane.exists_section_of_close_param
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T15:07:19.605827+00:00
-- url     : https://prove2.me/theorems/b43bccde-01cb-5ced-a3b6-6b76a5e0150b
-- title:
--   Sections over a punctured disk from a parametrization with base component close to the identity
-- statement:
--   Let $D\subset\mathbb C$ be the open unit disk, $\Gamma_0\subset D$ finite and $w(z)=\prod_{q\in\Gamma_0}|z-q|$ (`cylWeight Γ₀`). Let $\beta>0$ and $K\in\mathbb R$.
--
--   There is $K'$, and for every $\kappa>0$ there is $\kappa_1>0$, such that the following holds. Let $\pi,b:\mathbb C\to\mathbb C$ be smooth on $\bar D\setminus\Gamma_0$ with, on $D\setminus\Gamma_0$,
--   $$|\pi(z)-z|\le\kappa_1w,\quad\|D\pi-\mathrm{id}\|\le\kappa_1,\quad|b|\le\kappa_1w^\beta,\quad w\|Db\|\le\kappa_1w^\beta,$$
--   $$w^k\|D^k\pi\|\le Kw,\quad w^k\|D^kb\|\le K\qquad(1\le k\le3),$$
--   and suppose that $|\pi(z)|=1$ and $b(z)\in\mathbb R$ for $|z|=1$. Then $\pi$ is a bijection of $D\setminus\Gamma_0$ onto itself with bijective derivatives, and there is $v:\mathbb C\to\mathbb C$, smooth on $\mathbb C\setminus\Gamma_0$ and real on the unit circle, such that $v\circ\pi=b$ on $D\setminus\Gamma_0$ and, on $D\setminus\Gamma_0$,
--   $$|v|\le\kappa w^\beta,\qquad w\|Dv\|\le\kappa w^\beta,\qquad w^3\|D^3v\|\le K'.$$
--
--   Role: turns a parametrized surface near the zero section of a trivial bundle over a punctured disk into a section, with estimates in the cylindrical metric that are uniform up to the punctures and the boundary. Used for `FiniteEnergyPlane.exists_graph_param_of_close_graphChart`.
--
--   **Formalization Note** The map $\pi$ is called `pr`. Points of the unit circle are written `ccwLoop 1 t`. $D^k$ is `iteratedFDeriv ℝ k` and $w^\beta$ is a real power. $K'$ does not depend on $\kappa$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Reparametrization of a map over a punctured disk by its base component. Let `Γ₀` be a finite subset of the open unit disk,
`w = cylWeight Γ₀`, `β > 0` and `K ∈ ℝ`. There is `K'`, and for every `κ > 0` a `κ₁ > 0`, such that the following holds for maps
`pr, b : ℂ → ℂ`, smooth on the closed unit disk minus `Γ₀`, with `‖pr - id‖ ≤ κ₁ w`, `‖D pr - id‖ ≤ κ₁`, `‖b‖ ≤ κ₁ w ^ β`,
`w ‖Db‖ ≤ κ₁ w ^ β`, `w ^ k ‖D^k pr‖ ≤ K w` and `w ^ k ‖D^k b‖ ≤ K` (`1 ≤ k ≤ 3`) on the punctured open disk, `pr` preserving the
unit circle and `b` real on it: `pr` is a bijection of the punctured open disk with bijective derivative, and `b = v ∘ pr` there
for some `v`, smooth off `Γ₀` and real on the unit circle, with `‖v‖ ≤ κ w ^ β`, `w ‖Dv‖ ≤ κ w ^ β`, `w ^ 3 ‖D³v‖ ≤ K'`. -/
theorem exists_section_of_close_param (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ pr b : ℂ → ℂ,
      ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ₁ * cylWeight Γ₀ z ∧
        ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ₁ ∧
        ‖b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β ∧
        cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β) →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K * cylWeight Γ₀ z ∧
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K) →
      (∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1 ∧ (b (ccwLoop 1 t)).im = 0) →
      ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧ (∀ t : ℝ, (v (ccwLoop 1 t)).im = 0) ∧
        BijOn pr (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), Function.Bijective (fderiv ℝ pr z) ∧
          v (pr z) = b z) ∧
        ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K' := by
  sorry

end FiniteEnergyPlane
