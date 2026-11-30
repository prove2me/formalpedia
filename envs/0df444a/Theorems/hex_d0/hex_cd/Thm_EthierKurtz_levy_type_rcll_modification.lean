-- Prove2me | Theorems.hex_d0.hex_cd.Thm_EthierKurtz_levy_type_rcll_modification
-- name    : EthierKurtz.levy_type_rcll_modification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:45:51.214798+00:00
-- url     : https://prove2.me/theorems/d0cd4663-31dc-406a-b00e-2baff47c5a25
-- title:
--   Càdlàg modification of Lévy-type martingale-problem solutions
-- statement:
--   Let $d\ge 1$ and let $a$, $b$, $\nu$, $\mu$ satisfy the hypotheses of the mission's main theorem: $a(t,x)$ is a continuous, bounded, symmetric, pointwise positive definite linear map on $\mathbb R^d$; $b(t,x)$ is Borel and bounded; each $\nu(t,x,\cdot)$ integrates $w(y)=\frac{|y|^2}{1+|y|^2}$, and for every Borel $\Gamma$ the map $(t,x)\mapsto\int_\Gamma w\,d\nu(t,x,\cdot)$ is bounded and continuous; $\mu$ is a probability measure on $\mathbb R^d$. A solution of the martingale problem for $(L_t,\mu)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t L_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0$$
--   for all $f\in C_c^\infty(\mathbb R^d)$, $0\le r_1,\dots,r_n\le s\le t$ and bounded continuous $h_i$, where $L_t$ is the compensated Lévy-type operator (3.21).
--
--   **Statement.** Every solution $X$ of the martingale problem for $(L_t,\mu)$ on $(\Omega,\mathcal F,P)$ has a modification $Y$ with càdlàg paths that is again a solution: there is $Y$ such that for every $\omega$ the path $t\mapsto Y_t(\omega)$ is right-continuous on $[0,\infty)$ and has left limits at every $t>0$, $P(X_t=Y_t)=1$ for every $t\ge 0$, and $Y$ solves the martingale problem for $(L_t,\mu)$.
--
--   This is the path-regularity step used to pass from measurable solutions to solutions with sample paths in $D_{\mathbb R^d}[0,\infty)$ (Ethier–Kurtz, Chapter 4, Theorem 3.6 and Corollary 3.7): for $f\in C_c^\infty$ the process $f(X_t)-\int_0^t L_uf(X_u)du$ is a martingale with respect to the history of $X$, so $f(X)$ has right and left limits along the rationals, and the boundedness of the coefficients prevents explosion.
--
--   **Formalization Note.** Right-continuity is `ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t`, left limits are `∃ l, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 l)`; both are required for every sample point.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Section 3, Theorem 3.6 and Corollary 3.7 (pp. 175–178); applied to the operator (3.21) of Chapter 8, Section 3.

import Definitions.hex_ad.hex_e6.Def_EthierKurtz_levyTypeOperator
import Definitions.hex_e9.hex_94.Def_EthierKurtz_SolvesLevyTypeMartingaleProblem

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

theorem EthierKurtz.levy_type_rcll_modification (d : ℕ) [NeZero d]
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
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P X →
          ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => Y s w) (Set.Ici t) t) ∧
            (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => Y s w) (𝓝[<] t) (𝓝 l)) ∧
            (∀ t, X t =ᵐ[P] Y t) ∧
            EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P Y := by sorry
