-- Prove2me | Theorems.hex_49.hex_ab.Thm_EthierKurtz_levy_type_martingale_marginal_unique
-- name    : EthierKurtz.levy_type_martingale_marginal_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T12:06:38.034107+00:00
-- url     : https://prove2.me/theorems/49abfd55-65ce-5f90-9e5a-27ab83aaf163
-- title:
--   Theorem 3.3 (uniqueness core) — one-dimensional marginals of Lévy-type solutions are unique
-- statement:
--   Let $d\ge 1$ and write points of space–time as $z=(t,x)\in[0,\infty)\times\mathbb R^d$. Assume:
--
--   1. the covariance field $a(t,x)$ is a continuous, bounded, symmetric linear map on $\mathbb R^d$ with $\langle u,a(t,x)u\rangle>0$ for every $u\neq0$;
--   2. the drift $b(t,x)\in\mathbb R^d$ is Borel measurable and bounded;
--   3. for each $(t,x)$, $\nu(t,x,dy)$ is a measure of jump displacements with $\int \frac{|y|^2}{1+|y|^2}\,\nu(t,x,dy)<\infty$, and for every Borel set $\Gamma$ the weighted mass $(t,x)\mapsto\int_\Gamma \frac{|y|^2}{1+|y|^2}\,\nu(t,x,dy)$ is bounded and continuous;
--   4. $\mu$ is a probability measure on $\mathbb R^d$.
--
--   Let $L_t$ be the compensated Lévy-type operator
--   $$L_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\,\partial_{ij}f(x)+\nabla f(x)\cdot b(t,x)+\int\Big(f(x+y)-f(x)-\frac{\nabla f(x)\cdot y}{1+|y|^2}\Big)\nu(t,x,dy)$$
--   acting on $f\in C_c^\infty(\mathbb R^d)$. A *solution* of the martingale problem for $(L_t,\mu)$ on a probability space $(\Omega,\mathcal F,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0$$
--   for all $f\in C_c^\infty$, $0\le r_1,\dots,r_n\le s\le t$ and bounded continuous $h_i$.
--
--   **Statement.** Under these hypotheses, if $X^{(1)}$ on $(\Omega_1,P_1)$ and $X^{(2)}$ on $(\Omega_2,P_2)$ are two solutions of the martingale problem for $(L_t,\mu)$ with the same initial law $\mu$, then for every $t\ge0$
--   $$P_1\circ (X^{(1)}_t)^{-1}=P_2\circ (X^{(2)}_t)^{-1}.$$
--
--   This is the analytic core of the uniqueness half of Ethier–Kurtz, Chapter 8, Theorem 3.3 (Stroock's theorem): uniqueness of one-dimensional distributions for all initial laws. Since the hypotheses are invariant under time shifts $(t,x)\mapsto(t+s,x)$ of the coefficients, the general fact that one-dimensional uniqueness for all (time-shifted) problems implies uniqueness of all finite-dimensional distributions (Ethier–Kurtz, Chapter 4, Theorem 4.2) upgrades it to the full uniqueness statement.
--
--   **Formalization Note.** Hypotheses and solution predicate are verbatim those of `EthierKurtz.levy_type_martingale_well_posed`.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3, printed pp. 379–380 (uniqueness part), with Chapter 4, Section 4, Theorem 4.2, printed p. 184; D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209–244.

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_martingale_marginal_unique (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (ha : Continuous a) (hb : Measurable b)
    (hbounded : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hpos : ∀ z u, u ≠ 0 → 0 < inner ℝ u (a z u))
    (hfinite : ∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z))
    (hsetwise : ∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
      Continuous (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
      ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by sorry
