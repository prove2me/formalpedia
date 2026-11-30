-- Prove2me | Theorems.hex_d0.hex_63.Thm_EthierKurtz_tid_exists_small_oscillation
-- name    : EthierKurtz.tid_exists_small_oscillation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:51:56.562567+00:00
-- url     : https://prove2.me/theorems/d063b8bb-4aa0-5b6b-84f6-120c2617760a
-- title:
--   Existence for the diffusion martingale problem with bounded elliptic coefficients of small oscillation
-- statement:
--   **Existence for the diffusion martingale problem with bounded, uniformly elliptic coefficients of small oscillation.**
--
--   Fix $d\ge1$, $c>0$ and $M$. **Claim:** there is $\varepsilon=\varepsilon(d,c,M)>0$ with the following property. Let $a,b$ be Borel measurable, and suppose:
--
--   1. $a$ is symmetric with $\theta\cdot a(t,x)\theta\ge c|\theta|^2$;
--   2. $\|a\|\le M$ and $|b|\le M$;
--   3. $\sup_{t,x}\|a(t,x)-a_0(t)\|\le\varepsilon$ for some measurable $a_0$ depending on time only.
--
--   Then for every probability measure $\mu$ there is a solution of the martingale problem for $(G_t,\mu)$ with continuous sample paths, on some probability space.
--
--   A *solution* of the martingale problem for $(G_t,\mu)$, $G_tf=\tfrac12\sum_{ij}a_{ij}(t,\cdot)\partial_{ij}f+b(t,\cdot)\cdot\nabla f$, on a probability space $(\Omega,P)$ is a jointly measurable process $X$ with $X_0\sim\mu$ such that for all $f\in C_c^\infty(\mathbb R^d)$, $0\le s\le t$, history times $r_i\le s$ and bounded continuous $h_i$,
--   $$E\Big[\Big(f(X_t)-f(X_s)-\int_s^tG_uf(X_u)\,du\Big)\prod_ih_i(X_{r_i})\Big]=0.$$
--
--   This is the existence half of the Stroock–Varadhan theory used in Ethier–Kurtz, Chapter 8, Theorem 1.7, in the class where the small-oscillation uniqueness theorem applies. (Existence in fact holds for every bounded measurable uniformly elliptic $a$; the smallness condition is included so that both theorems cover the same class.)
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 6 (existence, Theorem 6.1.7) and Section 6.4 (Girsanov transformation for bounded measurable drift); Krylov (1974) for bounded measurable uniformly elliptic coefficients; used for Ethier–Kurtz, Markov Processes (Wiley 1986), Chapter 8, Theorem 1.7.

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
import Definitions.hex_af.hex_6f.Def_EthierKurtz_SolvesTimeInhomogeneousDiffusion

open MeasureTheory Filter
open scoped NNReal Topology ContDiff

namespace EthierKurtz

theorem tid_exists_small_oscillation (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Measurable a → Measurable b →
      (∀ z u v, inner ℝ (a z u) v = inner ℝ u (a z v)) →
      (∀ z (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a z θ)) →
      (∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) →
      (∃ a₀ : ℝ≥0 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Measurable a₀ ∧ ∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), ‖a (t, x) - a₀ t‖ ≤ ε) →
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ →
      ∃ (Ω : Type) (m : MeasurableSpace Ω),
        letI : MeasurableSpace Ω := m
        ∃ P : Measure Ω, IsProbabilityMeasure P ∧
          ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
            (∀ w, Continuous (fun t => X t w)) ∧
            SolvesTimeInhomogeneousDiffusion a b μ P X := by sorry
