-- Prove2me | Theorems.hex_d4.hex_0f.Thm_EthierKurtz_gaussian_potential_estimates
-- name    : EthierKurtz.gaussian_potential_estimates
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:21:35.748448+00:00
-- url     : https://prove2.me/theorems/d40f07aa-68a9-5ef2-b90a-52020f8e1e36
-- title:
--   $L^p$ estimates for the Gaussian potential with time-dependent coefficients
-- statement:
--   Let $d\ge1$, $0<c\le M$, and write $E=\mathbb R^d$. Let $a_0:\mathbb R\to\mathbb R^{d\times d}$ be measurable with $a_0(t)$ symmetric, $c|\theta|^2\le\langle\theta,a_0(t)\theta\rangle$ and $\|a_0(t)\|\le M$, and put $L_0(t)=\tfrac12\sum_{i,j}a_0^{ij}(t)\partial_i\partial_j$.
--
--   There are an exponent $p>\frac{d+2}{2}$ and constants $C_1,C_2\ge0$ (depending only on $d,c,M$) such that for every $\lambda\ge1$ there is $C_0$ with the following property. For every $h\in C_c^\infty(\mathbb R\times E)$ there is a function $u:\mathbb R\times E\to\mathbb R$ (the Gaussian potential $u=(\lambda-\partial_t-L_0)^{-1}h$) such that
--
--   1. $u$ is continuous, $u(t,\cdot)\in C^\infty$ for each $t$, and $\nabla_x u$, $D_x^2u$ are jointly continuous and bounded;
--   2. $u$ solves the backward equation in integrated form: for all $x$ and $s\le t$,
--   $$u(t,x)-u(s,x)=\int_s^t\big(\lambda u(r,x)-L_0(r)u(r,\cdot)(x)-h(r,x)\big)\,dr;$$
--   3. the estimates
--   $$\sup|u|\le C_0\|h\|_{L^p},\qquad \|\nabla_x u\|_{L^p}\le \frac{C_1}{\sqrt\lambda}\|h\|_{L^p},\qquad \|D_x^2u\|_{L^p}\le C_2\|h\|_{L^p}$$
--   hold, all norms being taken over $\mathbb R\times E$ with Lebesgue measure.
--
--   The second-derivative bound is the parabolic Calderón–Zygmund estimate; its constant does not depend on $\lambda$. These estimates drive the Stroock–Varadhan perturbation argument for martingale problems whose diffusion matrix has small oscillation around $a_0(t)$.
--
--   **Formalization Note** The derivatives are Fréchet derivatives in $x$; $D^2_xu$ is measured in operator norm, and $L_0(r)$ is `diffusionOperator` with constant coefficients $a_0(r)$ and zero drift.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, §7.1 (the operator $G_\lambda$ for coefficients $a(t)$ independent of $x$ and its $L^p$ estimates, based on the Calderón–Zygmund estimates of the Appendix); see also Krylov, Lectures on Elliptic and Parabolic Equations in Sobolev Spaces (AMS GSM 96, 2008), Ch. 4.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

namespace EthierKurtz

theorem gaussian_potential_estimates (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ p : ℝ, ((d : ℝ) + 2) / 2 < p ∧ ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ lam : ℝ, 1 ≤ lam → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Measurable a₀ →
      (∀ t u v, inner ℝ (a₀ t u) v = inner ℝ u (a₀ t v)) →
      (∀ t (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a₀ t θ)) →
      (∀ t, ‖a₀ t‖ ≤ M) →
      ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous u ∧
        (∀ t, ContDiff ℝ ∞ (fun x => u (t, x))) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fun x => u (z.1, x)) z.2) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2) ∧
        (∃ B : ℝ, ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2‖ ≤ B) ∧
        (∀ z, ENNReal.ofReal |u z| ≤
          ENNReal.ofReal C₀ * eLpNorm h (ENNReal.ofReal p) volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
          u (t, x) - u (s, x) = ∫ r in s..t,
            (lam * u (r, x) - diffusionOperator (fun _ => a₀ r) (fun _ => 0)
              (fun y => u (r, y)) x - h (r, x))) ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun x => u (z.1, x)) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume := by sorry

end EthierKurtz
