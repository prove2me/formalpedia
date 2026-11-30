-- Prove2me | Theorems.hex_5f.hex_3e.Thm_EthierKurtz_levy_type_resolvent_identity
-- name    : EthierKurtz.levy_type_resolvent_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:46.999598+00:00
-- url     : https://prove2.me/theorems/5f3eaa04-fbb4-59ab-85b9-ac8db2e17fc1
-- title:
--   Resolvent (Dynkin) identity for Lévy-type martingale problems
-- statement:
--   Let $a(t,x)$ (symmetric $d\times d$ matrices), $b(t,x)\in\mathbb R^d$ be bounded measurable coefficients and let $\nu(t,x)$ be a measurable family of Lévy measures on $\mathbb R^d$ with $\int \frac{|y|^2}{1+|y|^2}\,\nu(t,x,dy)$ bounded. Write
--   $$
--   L_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+b(t,x)\cdot\nabla f(x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy)
--   $$
--   for the Lévy-type operator, and let $X$ be a (merely jointly measurable) solution of the martingale problem for $(L_t)$ with initial law $\mu$ on a probability space $(\Omega,P)$.
--
--   **Theorem (resolvent identity).** For every smooth space–time function $u:\mathbb R\times\mathbb R^d\to\mathbb R$ whose derivatives of order $\le 3$ are bounded and every $\lambda>0$,
--   $$
--   E\,u(0,X_0)+E\int_0^\infty e^{-\lambda r}\big(\partial_t u+L_r u(r,\cdot)-\lambda u\big)(r,X_r)\,dr=0 .
--   $$
--
--   This is Dynkin's formula for time-dependent test functions, integrated against the exponential weight; it is the starting point of Krylov-type estimates for occupation functionals of martingale-problem solutions, and needs no path regularity of $X$.
--
--   **Formalization Note.** $\partial_tu$ is `fderiv ℝ u z (1,0)`; $L_r$ is `EthierKurtz.levyTypeOperator` at time `r.toNNReal`; the hypothesis on $\nu$ is measurability of $z\mapsto\int_\Gamma \frac{|y|^2}{1+|y|^2}\,d\nu(z)$ for each Borel $\Gamma$ plus a uniform bound.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley 1986, Chapter 4, Lemma 3.2 and Section 4.3 (time-dependent test functions); Chapter 8, Section 3 (Lévy-type generators); N. V. Krylov, Controlled Diffusion Processes (1980), Section 2.2

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_resolvent_identity (d : ℕ)
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Measurable a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hmeas : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)))
    (hbdd : ∃ M : ℝ, ∀ z, ∫ y, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (hX : EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ ∞ u)
    (hub : ∃ B : ℝ, ∀ k : ℕ, k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B)
    (lam : ℝ) (hlam : 0 < lam) :
    ∫ w, u (0, X 0 w) ∂P +
      ∫ w, (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(lam * r)) *
        (fderiv ℝ u (r, X r.toNNReal w) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) -
          lam * u (r, X r.toNNReal w) +
          EthierKurtz.levyTypeOperator a b ν (fun x => u (r, x)) r.toNNReal (X r.toNNReal w))) ∂P = 0 := by
  sorry
