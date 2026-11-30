-- Prove2me | Theorems.hex_7c.hex_bb.Thm_EthierKurtz_rightCont_martingale_modulus
-- name    : EthierKurtz.rightCont_martingale_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:12:32.962765+00:00
-- url     : https://prove2.me/theorems/7cbb0b24-132c-4106-b795-6958d610ad00
-- title:
--   Modulus bound for right-continuous $L^2$ martingales with controlled compensator
-- statement:
--   This is a continuous-time modulus-of-continuity estimate for right-continuous square-integrable martingales whose compensator grows at most linearly up to an integrable error. It is used in the proof of relative compactness in Ethier–Kurtz, Theorem 7.4.1.
--
--   Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$. Let $N=(N_t)_{t\ge0}$ be a real martingale with right-continuous paths and $N_t\in L^2(P)$ for every $t$, and let $Q=(Q_t)_{t\ge 0}$ be a real process such that $N^2-Q$ is a martingale. Suppose there are $c\ge0$ and $\kappa:\Omega\to[0,\infty]$ with $\int\kappa\,dP<\infty$ such that, for every $\omega$ and all $s\le t$,
--
--   $$
--   (Q_t(\omega)-Q_s(\omega))^+\le c\,(t-s)+\kappa(\omega).
--   $$
--
--   Then for every $T\ge0$, $\delta>0$, integer $K\ge1$ and $\varepsilon>0$,
--
--   $$
--   P\Big(\exists\,s\le t\le T,\ t\le s+\delta:\ |N_t-N_s|\ge5\varepsilon\Big)\le P(\Lambda_\varepsilon)+\frac{c(T+2)+\int\kappa\,dP}{K\varepsilon^2}+\frac{K\big(2c\delta+\int\kappa\,dP\big)}{\varepsilon^2},
--   $$
--
--   where $\Lambda_\varepsilon$ is the event that for infinitely many $m$ there is an integer $k\ge0$ with $(k+1)2^{-m}\le T+1$ and $|N_{(k+1)2^{-m}}-N_{k2^{-m}}|\ge\varepsilon$.
--
--   For càdlàg $N$, the event $\Lambda_\varepsilon$ is contained in the event that $N$ has a jump of size at least $\varepsilon$ in $(0,T+1]$. The estimate therefore bounds short-time oscillations of $N$ by its jumps and the growth of its compensator. Taking $K$ large and then $\delta$ small yields the modulus condition needed for C-tightness.
--
--   **Formalization Note** Probabilities are taken with `P.real`. The event on the left need not be measurable. The jump event is expressed through dyadic grid increments using `∃ᶠ m in atTop`.
-- source:
--   Ethier, Kurtz, Markov Processes: Characterization and Convergence (1986), Chapter 7, proof of Theorem 7.4.1 (relative compactness of the localized processes)

import Mathlib

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz

/-- Continuous-time modulus bound for a right-continuous square-integrable martingale with
controlled compensator; the jump contribution is the event that dyadic-grid increments of
size `≥ ε` occur at arbitrarily fine scales. -/
theorem rightCont_martingale_modulus {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (N Q : ℝ≥0 → Ω → ℝ) (hN : Martingale N ℱ P) (hN2 : ∀ t, MemLp (N t) 2 P)
    (hg : Martingale (fun t ω => N t ω ^ 2 - Q t ω) ℱ P)
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    (c : ℝ) (hc : 0 ≤ c) (κ : Ω → ℝ≥0∞) (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (s t : ℝ≥0), s ≤ t →
      ENNReal.ofReal (Q t ω - Q s ω) ≤ ENNReal.ofReal (c * ((t : ℝ) - s)) + κ ω)
    (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ s t : ℝ≥0, s ≤ t ∧ t ≤ T ∧ (t : ℝ) ≤ s + δ ∧ 5 * ε ≤ |N t ω - N s ω|} ≤
      P.real {ω | ∃ᶠ m in atTop, ∃ k : ℕ, ((k : ℝ≥0) + 1) / 2 ^ m ≤ T + 1 ∧
        ε ≤ |N (((k : ℝ≥0) + 1) / 2 ^ m) ω - N ((k : ℝ≥0) / 2 ^ m) ω|} +
      (c * (T + 2) + (∫⁻ ω, κ ω ∂P).toReal) / (K * ε ^ 2) +
      K * (2 * c * δ + (∫⁻ ω, κ ω ∂P).toReal) / ε ^ 2 := by sorry
end EthierKurtz
