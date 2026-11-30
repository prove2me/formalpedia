-- Prove2me | Theorems.hex_a6.hex_ec.Thm_EthierKurtz_time_inhomogeneous_diffusion_one_dim_unique_continuous
-- name    : EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:36:16.047023+00:00
-- url     : https://prove2.me/theorems/a6ecf969-8bc3-5bc2-b21c-a217acf3c49a
-- title:
--   One-dimensional uniqueness for continuous-path solutions of the time-inhomogeneous diffusion martingale problem
-- statement:
--   **Uniqueness of one-dimensional marginals among continuous-path solutions.**
--
--   This is the uniqueness core of Ethier–Kurtz, Chapter 8, Theorem 1.7, restricted to solutions with continuous sample paths. This is the setting of Stroock–Varadhan's path-space formulation.
--
--   Let $d\ge1$. Let $a:[0,\infty)\times\mathbb R^d\to\mathbb S^d_+$ and $b:[0,\infty)\times\mathbb R^d\to\mathbb R^d$ be Borel measurable and bounded on compact sets, with $a$ symmetric and nonnegative. Assume:
--
--   1. **Ellipticity:** for every $x$ and $T>0$ there is $\varepsilon>0$ with $\theta\cdot a(t,x)\theta\ge\varepsilon$ for all $t\le T$ and all unit vectors $\theta$.
--   2. **Spatial continuity:** for every $x$ and $T>0$, $\sup_{t\le T}\|a(t,y)-a(t,x)\|\to0$ as $y\to x$.
--   3. **Growth:** there is $K$ with $\|a(t,x)\|\le K(1+|x|^2)$ and $x\cdot b(t,x)\le K(1+|x|^2)$.
--
--   Let $E=\mathbb R^d$ and $G_tf(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+b(t,x)\cdot\nabla f(x)$. A *solution* of the martingale problem for $(G_t,\mu)$ on $(\Omega,\mathcal F,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that for all $f\in C_c^\infty(E)$, $0\le s\le t$, times $r_1,\dots,r_n\le s$ and bounded continuous $h_i$,
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^tG_uf(X_u)\,du\Big)\prod_i h_i(X_{r_i})\Big]=0.$$
--
--   **Claim.** Let $X$ (on $(\Omega,P)$) and $Y$ (on $(\Omega',Q)$) be solutions with the same initial law $\mu$, and assume every sample path of $X$ and of $Y$ is continuous. Then $P\circ X_t^{-1}=Q\circ Y_t^{-1}$ for every $t\ge0$.
--
--   Together with the existence of continuous modifications (`EthierKurtz.tid_solution_continuous_modification`), this gives uniqueness of one-dimensional marginals among all measurable solutions.
-- source:
--   Ethier–Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), Chapter 8, Section 1, Theorem 1.7 (uniqueness part), printed pp. 370–371; path-space form as in Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Theorem 7.2.1 and Chapter 10.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem time_inhomogeneous_diffusion_one_dim_unique_continuous (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Measurable a) (hb : Measurable b)
    (hsym : ∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v))
    (hnonneg : ∀ z u, 0 ≤ inner ℝ u (a z u))
    (hlocal : ∀ C : Set (ℝ≥0 × EuclideanSpace ℝ (Fin d)), IsCompact C →
      ∃ M : ℝ, ∀ z ∈ C, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M)
    (helliptic : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ≥0, t ≤ T →
        ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = 1 →
          ε ≤ inner ℝ θ (a (t, x) θ))
    (hspatial : ∀ (x : EuclideanSpace ℝ (Fin d)) (T : ℝ≥0), 0 < T →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ y : EuclideanSpace ℝ (Fin d), ‖y - x‖ < δ →
          ∀ t : ℝ≥0, t ≤ T → ‖a (t, y) - a (t, x)‖ < ε)
    (hgrowth : ∃ K : ℝ, ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      ‖a (t, x)‖ ≤ K * (1 + ‖x‖ ^ 2) ∧
      inner ℝ x (b (t, x)) ≤ K * (1 + ‖x‖ ^ 2))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ P : Measure Ω, IsProbabilityMeasure P →
        ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
          (∀ w, Continuous (fun t => X t w)) →
          SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                (∀ w, Continuous (fun t => Y t w)) →
                SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by sorry
