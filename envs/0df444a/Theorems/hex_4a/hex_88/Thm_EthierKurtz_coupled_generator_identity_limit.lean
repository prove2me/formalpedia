-- Prove2me | Theorems.hex_4a.hex_88.Thm_EthierKurtz_coupled_generator_identity_limit
-- name    : EthierKurtz.coupled_generator_identity_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:57:05.47371+00:00
-- url     : https://prove2.me/theorems/4a889dd2-5953-4a2d-9702-362d3cbeab9b
-- title:
--   Martingale-problem identities pass to coupled locally uniform limits
-- statement:
--   Let $a$ and $b$ be continuous coefficient fields on $\mathbb R^d$ with generator $Gf=\frac12\sum_{i,j}a_{ij}\partial_i\partial_jf+\sum_ib_i\partial_if$. Suppose a probability space carries a continuous process $Z$ and càdlàg processes $Z_n$ such that:
--
--   - each $Z_n$ has the complete path law of a càdlàg process $Y_n$ on $(\Omega_n,P_n)$;
--   - almost surely, $Z_n\to Z$ uniformly on compact time intervals.
--
--   Fix a smooth compactly supported $f$, times $s\le t$, times $q_1,\dots,q_k$, and bounded continuous functions $h_i$. If
--
--   $$
--   E_n\Bigl[\Bigl(f(Y_n(t))-f(Y_n(s))-\int_s^tGf(Y_n(u))\,du\Bigr)\prod_ih_i(Y_n(q_i))\Bigr]\longrightarrow0,
--   $$
--
--   then the same identity holds exactly for the limit:
--
--   $$
--   E\Bigl[\Bigl(f(Z(t))-f(Z(s))-\int_s^tGf(Z(u))\,du\Bigr)\prod_ih_i(Z(q_i))\Bigr]=0 .
--   $$
--
--   This is the passage to the limit in the martingale-problem identities that identifies limit points as solutions (Ethier–Kurtz, Chapter 4, Section 8, and the proof of Chapter 7, Theorem 4.1).
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 4, Section 8 and Chapter 7, proof of Theorem 4.1 (pp. 354-355)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (G) passing the generator identity to the limit along a coupling. -/
theorem coupled_generator_identity_limit {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {d : ℕ} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (Y : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hYmeas : ∀ n t, Measurable (Y n t)) (hYpath : ∀ n, HasCadlagPaths (Y n))
    (Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})))
    [IsProbabilityMeasure Q]
    (hlaw : ∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => Y n t w) (P n))
    (hconv : ∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hlim : Tendsto (fun n => ∫ w,
        (f (Y n t w) - f (Y n s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (Y n u.toNNReal w)) *
        ∏ i, h i (Y n (q i) w) ∂P n) atTop (𝓝 0)) :
    ∫ z, (f (z.1.val t) - f (z.1.val s) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (z.1.val u.toNNReal)) *
        ∏ i, h i (z.1.val (q i)) ∂Q = 0 := by sorry
