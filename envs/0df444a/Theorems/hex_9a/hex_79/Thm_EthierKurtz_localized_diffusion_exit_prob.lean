-- Prove2me | Theorems.hex_9a.hex_79.Thm_EthierKurtz_localized_diffusion_exit_prob
-- name    : EthierKurtz.localized_diffusion_exit_prob
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:56:57.236621+00:00
-- url     : https://prove2.me/theorems/9a791a83-536a-46c7-b287-9f7eb38bba13
-- title:
--   Local solutions agree with the well-posed solution up to exit (stopped martingale problem)
-- statement:
--   Let $a$ and $b$ be continuous coefficient fields on $\mathbb R^d$ with generator $Gf=\frac12\sum_{i,j}a_{ij}\partial_i\partial_jf+\sum_ib_i\partial_if$. Assume the continuous-path martingale problem for $G$ is well posed for every initial law. Fix an initial law $\nu$ and let $L$ be the law of the unique solution for $(G,\nu)$.
--
--   Let $Y$ be a continuous process with $Y(0)\sim\nu$ that solves the martingale problem only **locally**: for every smooth $f$ whose support has closure inside the open ball $\{|x|<r\}$, all times $q_1,\dots,q_k\le s\le t$ and all bounded continuous $h_i$,
--
--   $$
--   E\Bigl[\Bigl(f(Y(t))-f(Y(s))-\int_s^tGf(Y(u))\,du\Bigr)\prod_ih_i(Y(q_i))\Bigr]=0 .
--   $$
--
--   Then for every $r'<r$ and $T\ge0$,
--
--   $$
--   P\bigl(\exists\, t\le T:\ |Y(t)|\ge r'\bigr)=L\bigl(\exists\, t\le T:\ |x(t)|\ge r'\bigr).
--   $$
--
--   In fact $Y$ stopped at its first exit from the closed ball of radius $r'$ has the same law as the solution stopped there. This is the uniqueness part of Ethier–Kurtz, Chapter 4, Theorem 6.1 (well-posedness of the stopped martingale problem), in the continuous-path setting. It is what removes the localization in the proof of Chapter 7, Theorem 4.1.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Theorem 6.1 (stopped martingale problem), used in the proof of Chapter 7, Theorem 4.1

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (D) localization: a continuous solution of the martingale problem for test functions
supported in a ball agrees with the global solution up to exit of any smaller ball. -/
theorem localized_diffusion_exit_prob {Λ : Type*} [MeasurableSpace Λ] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (hwellposed : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
        IsContinuousDiffusionLaw a b ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure Λ) [IsProbabilityMeasure Q]
    (Y : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d))
    (hYmeas : ∀ t, Measurable (Y t)) (hYcont : ∀ w, Continuous (fun t => Y t w))
    (h0 : Measure.map (Y 0) Q = ν) (r : ℝ)
    (hloc : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball 0 r →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∫ w, (f (Y t w) - f (Y s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y u.toNNReal w)) *
        ∏ i, h i (Y (q i) w) ∂Q = 0)
    (L : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
    (hL : IsContinuousDiffusionLaw a b ν
          (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (r' : ℝ) (hr' : r' < r) (T : ℝ≥0) :
    Q {w | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖Y t w‖} =
      (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
        {x | ∃ t : ℝ≥0, t ≤ T ∧ r' ≤ ‖x.val t‖} := by sorry
