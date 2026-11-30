-- Prove2me | Theorems.hex_88.hex_98.Thm_EthierKurtz_time_inhomogeneous_diffusion_one_dim_unique
-- name    : EthierKurtz.time_inhomogeneous_diffusion_one_dim_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T13:13:50.111526+00:00
-- url     : https://prove2.me/theorems/88988528-0ecb-4c4c-82b7-328a7d59fbc3
-- title:
--   Uniqueness of one-dimensional marginals for the time-inhomogeneous diffusion martingale problem
-- statement:
--   This is the uniqueness core of Ethier–Kurtz, Chapter 8, Theorem 1.7, in the one-dimensional-distribution form to which Chapter 4, Theorem 4.2 reduces well-posedness.
--
--   Let $d\ge 1$ and write $E=\mathbb R^d$. Let $a:[0,\infty)\times E\to\mathbb S^d_+$ (symmetric nonnegative matrices, acting as linear maps) and $b:[0,\infty)\times E\to E$ be jointly Borel measurable and locally bounded. Assume:
--
--   1. **Pointwise ellipticity, uniform in bounded time:** for every $x\in E$ and $T>0$ there is $\varepsilon>0$ with $\theta\cdot a(t,x)\theta\ge\varepsilon$ for all $0\le t\le T$ and all unit vectors $\theta$.
--   2. **Spatial continuity, uniform in bounded time:** for every $x$ and $T>0$, $\sup_{0\le t\le T}\|a(t,y)-a(t,x)\|\to0$ as $y\to x$.
--   3. **Growth:** there is $K$ with $\|a(t,x)\|\le K(1+|x|^2)$ and $x\cdot b(t,x)\le K(1+|x|^2)$ for all $t,x$.
--
--   Let $G_t f(x)=\tfrac12\sum_{i,j}a_{ij}(t,x)\partial_{ij}f(x)+b(t,x)\cdot\nabla f(x)$, and let $\mu$ be a probability measure on $E$. A *solution* of the time-inhomogeneous martingale problem for $(G_t,\mu)$ on a probability space $(\Omega,\mathcal F,P)$ is a jointly measurable process $X:[0,\infty)\times\Omega\to E$ with $X(0)\sim\mu$ such that for every $f\in C_c^\infty(E)$, all $0\le s\le t$, all times $r_1,\dots,r_n\le s$ and all bounded continuous $h_1,\dots,h_n$,
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^t G_uf(X_u)\,du\Big)\prod_{i=1}^n h_i(X_{r_i})\Big]=0.$$
--
--   **Claim.** If $X$ (on $(\Omega,P)$) and $Y$ (on $(\Omega',Q)$) are two solutions of the martingale problem for $(G_t,\mu)$, then for every $t\ge0$
--   $$P\circ X_t^{-1}=Q\circ Y_t^{-1}.$$
--
--   Since the hypotheses are invariant under time shifts $(a,b)\mapsto(a(r+\cdot,\cdot),b(r+\cdot,\cdot))$, this statement applied to all shifted problems yields uniqueness of all finite-dimensional distributions (see `EthierKurtz.tid_fdd_unique_of_shifted_one_dim_unique`).
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 1, Theorem 1.7 (uniqueness part), printed pp. 370–371; reduction of well-posedness to one-dimensional uniqueness: Chapter 4, Section 4, Theorem 4.2, printed p. 184.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem time_inhomogeneous_diffusion_one_dim_unique (d : ℕ) [NeZero d]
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
          SolvesTimeInhomogeneousDiffusion a b μ P X →
          ∀ (Ω' : Type) (m' : MeasurableSpace Ω'),
            letI : MeasurableSpace Ω' := m'
            ∀ Q : Measure Ω', IsProbabilityMeasure Q →
              ∀ Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d),
                SolvesTimeInhomogeneousDiffusion a b μ Q Y →
                ∀ t : ℝ≥0, Measure.map (X t) P = Measure.map (Y t) Q := by sorry
