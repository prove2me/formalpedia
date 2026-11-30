-- Prove2me | Theorems.hex_4c.hex_6e.Thm_EthierKurtz_levy_type_small_oscillation_unique
-- name    : EthierKurtz.levy_type_small_oscillation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:43.735991+00:00
-- url     : https://prove2.me/theorems/4c6ed5e9-3f62-5555-a39d-ff8605df43b0
-- title:
--   Uniqueness for Lévy-type martingale problems with small oscillation
-- statement:
--   For coefficients $(a,b,\nu)$ write $w(y)=\frac{|y|^2}{1+|y|^2}$ and let $L_t$ be the compensated Lévy-type operator
--   $$L_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy).$$
--   A solution of the martingale problem for $(L_t,\mu)$ is a jointly measurable process $X$ on a probability space with $X_0\sim\mu$ and
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0$$
--   for all $f\in C_c^\infty(\mathbb R^d)$, $0\le r_1,\dots,r_n\le s\le t$ and bounded continuous $h_i$. The time-shifted problem from time $s$ uses the coefficients $(t,x)\mapsto(a,b,\nu)(t+s,x)$.
--
--   **Statement.** Let $a_0$ be a symmetric linear map on $\mathbb R^d$ with $\langle u,a_0u\rangle\ge c|u|^2$ for some $c>0$. There is $\varepsilon>0$ (depending on $a_0$, $c$, $d$) with the following property. Let $(a,b,\nu)$ be Borel measurable coefficients such that
--
--   1. $a(t,x)$ is symmetric and $\|a(t,x)-a_0\|\le\varepsilon$ for all $(t,x)$;
--   2. $b$ is bounded;
--   3. $\int w\,d\nu(t,x,\cdot)<\infty$, and for every Borel $\Gamma$ the map $(t,x)\mapsto\int_\Gamma w\,d\nu(t,x,\cdot)$ is measurable and bounded;
--   4. small jumps are small: for some $\rho>0$, $\int_{|y|\le\rho}w\,d\nu(t,x,\cdot)\le\varepsilon$ for all $(t,x)$;
--   5. jumps are localized in space: $\nu(t,x,\cdot)=0$ for $|x|>R$, for some $R$.
--
--   Then for every initial law $\mu$, any two solutions of the martingale problem for $(L_t,\mu)$ have the same one-dimensional distributions.
--
--   This is the perturbative core of Stroock's uniqueness theorem (Ethier–Kurtz, Chapter 8, Theorem 3.3; Stroock–Varadhan, Section 7.1): the operator $L_t$ is a small perturbation, in $L^p$, of the constant-coefficient heat operator $\tfrac12 a_0:\nabla^2$, using Calderón–Zygmund estimates for the space–time resolvent and a Krylov-type estimate for the occupation functional of a solution. No path regularity of the solutions is assumed.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3 (proof, pp. 379–380); D. W. Stroock and S. R. S. Varadhan, Multidimensional Diffusion Processes, Springer 1979, Section 7.1 (Theorem 7.1.6); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209–244.

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_small_oscillation_unique (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
      Measurable a → Measurable b → (∃ M : ℝ, ∀ z, ‖b z‖ ≤ M) →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z, ‖a z - a₀‖ ≤ ε) →
      (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) →
      (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
        Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
        ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M) →
      (∃ ρ : ℝ, 0 < ρ ∧ ∀ z, ∫ y in Metric.closedBall 0 ρ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z) ≤ ε) →
      (∃ R : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), R < ‖x‖ → ν (t, x) = 0) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
        letI : MeasurableSpace Ω₁ := m₁
        ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
          ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
            EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
            ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
              letI : MeasurableSpace Ω₂ := m₂
              ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                  EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                  ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by sorry
