-- Prove2me | Theorems.hex_8f.hex_61.Thm_EthierKurtz_levy_type_rcll_marginal_unique
-- name    : EthierKurtz.levy_type_rcll_marginal_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:51.804039+00:00
-- url     : https://prove2.me/theorems/8f61ab56-85f8-4750-ab0e-ea73a5346f6f
-- title:
--   One-dimensional uniqueness for càdlàg solutions of the Lévy-type martingale problem
-- statement:
--   Let $d\ge 1$ and let $a$, $b$, $\nu$, $\mu$ satisfy the hypotheses of the mission's main theorem: $a(t,x)$ is a continuous, bounded, symmetric, pointwise positive definite linear map on $\mathbb R^d$; $b(t,x)$ is Borel and bounded; each $\nu(t,x,\cdot)$ integrates $w(y)=\frac{|y|^2}{1+|y|^2}$, and for every Borel $\Gamma$ the map $(t,x)\mapsto\int_\Gamma w\,d\nu(t,x,\cdot)$ is bounded and continuous; $\mu$ is a probability measure on $\mathbb R^d$. A solution of the martingale problem for $(L_t,\mu)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0$$
--   for all $f\in C_c^\infty(\mathbb R^d)$, $0\le r_1,\dots,r_n\le s\le t$ and bounded continuous $h_i$, where $L_t$ is the compensated Lévy-type operator (3.21).
--
--   **Statement.** If $X^{(1)}$ on $(\Omega_1,P_1)$ and $X^{(2)}$ on $(\Omega_2,P_2)$ are two solutions of the martingale problem for $(L_t,\mu)$ whose sample paths are all càdlàg (right-continuous with left limits), then for every $t\ge 0$
--   $$P_1\circ\big(X^{(1)}_t\big)^{-1}=P_2\circ\big(X^{(2)}_t\big)^{-1}.$$
--
--   This is the uniqueness half of Stroock's theorem (Ethier–Kurtz, Chapter 8, Theorem 3.3) for solutions with sample paths in $D_{\mathbb R^d}[0,\infty)$. Together with the existence of càdlàg modifications it gives uniqueness of one-dimensional distributions for arbitrary measurable solutions.
--
--   **Formalization Note.** Right-continuity is `ContinuousWithinAt (fun s => X s w) (Set.Ici t) t`, left limits are `∃ l, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 l)`, for every sample point.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, Theorem 3.3, pp. 379–380 (uniqueness part); D. W. Stroock, Diffusion processes associated with Lévy generators, Z. Wahrsch. verw. Gebiete 32 (1975) 209–244.

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_rcll_marginal_unique (d : ℕ) [NeZero d]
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
          (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₁ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₁ s w) (𝓝[<] t) (𝓝 l)) →
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₂ s w) (Set.Ici t) t) →
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₂ s w) (𝓝[<] t) (𝓝 l)) →
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ := by sorry
