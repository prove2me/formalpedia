-- Prove2me | Theorems.hex_d4.hex_78.Thm_EthierKurtz_isContinuousDiffusionLaw_of_bcf_tests
-- name    : EthierKurtz.isContinuousDiffusionLaw_of_bcf_tests
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:56:46.594789+00:00
-- url     : https://prove2.me/theorems/d47840e8-c38b-5657-a10b-f8133c6ec44e
-- title:
--   Bounded continuous history tests suffice for the continuous diffusion martingale problem
-- statement:
--   Let $a$ and $b$ be continuous coefficient fields on $\mathbb R^d$ with generator $Gf=\frac12\sum_{i,j}a_{ij}\partial_i\partial_jf+\sum_ib_i\partial_if$. Let $Y$ be a measurable process with continuous paths on a probability space $(\Lambda,Q)$, with $Y(0)$ distributed as $\nu$. Suppose that for every smooth compactly supported $f$, all times $q_1,\dots,q_k\le s\le t$ and all **bounded continuous** $h_1,\dots,h_k$,
--
--   $$
--   E\Bigl[\Bigl(f(Y(t))-f(Y(s))-\int_s^tGf(Y(u))\,du\Bigr)\prod_ih_i(Y(q_i))\Bigr]=0 .
--   $$
--
--   Then the same identities hold for all bounded **measurable** $h_i$. Hence $Y$ solves the continuous-path martingale problem for $(G,\nu)$ in the sense of the mission's definition: the process $f(Y(t))-\int_0^tGf(Y(u))\,du$ is a martingale for the natural filtration of $Y$.
--
--   This is the usual reduction, by a monotone-class argument, from continuous to measurable history tests (Ethier–Kurtz, Chapter 4, Section 3, around (3.4)).
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Section 3, around (3.4)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (C) martingale identities against bounded continuous history tests suffice. -/
theorem isContinuousDiffusionLaw_of_bcf_tests {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d))
    (hYmeas : ∀ t, Measurable (Y t)) (hYcont : ∀ w, Continuous (fun t => Y t w))
    (h0 : Measure.map (Y 0) Q = ν)
    (hmart : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (Y t w) - f (Y s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)) *
        ∏ i, h i (Y (q i) w) ∂Q = 0) :
    IsContinuousDiffusionLaw a b ν Q Y := by sorry
