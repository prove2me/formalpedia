-- Prove2me | Theorems.hex_98.hex_b8.Thm_InterferenceDecision_fmc_lln
-- name    : InterferenceDecision.fmc_lln
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:45.634047+00:00
-- url     : https://prove2.me/theorems/98b85709-5e55-5704-a0dc-0c6392690c0f
-- title:
--   Weak law of large numbers for a Doeblin finite Markov chain
-- statement:
--   Let $T$ be a transition matrix on a finite set $S$ that satisfies a Doeblin condition: there are a state $s_0$ and $\delta>0$ with $T(s,s_0)\ge\delta$ for every $s$. Let $\varphi$ be a stationary distribution of $T$, $\mu$ any initial distribution and $f:S\to\mathbb R$. If $X_0\sim\mu$ and $X_{i+1}\sim T(X_i,\cdot)$, then
--
--   $$\frac1N\sum_{i<N} f(X_i)\;\to_p\;\sum_{x}\varphi(x)f(x)\qquad(N\to\infty).$$
--
--   The arrival chain of the platform satisfies the Doeblin condition (from every state the next customer finds no booked listing with probability bounded below), so this law of large numbers holds for the observations of the experiment from any initial state distribution.
-- source:
--   Markov chain ergodic theorem (e.g. G. L. Jones, On the Markov chain central limit theorem, Probab. Surveys 1, 2004); used in Theorems A.2, 3.2, 4.2 of Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4

import Mathlib
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Weak law of large numbers for a finite Markov chain satisfying a Doeblin condition
(`T(s, s₀) ≥ δ > 0` for all `s`): from any initial law `μ`, the empirical mean of `f` along the first
`N` states converges in probability to the stationary mean `∑_x φ(x) f(x)`. -/
theorem fmc_lln {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ) (hT : IsStochastic T)
    (s₀ : S) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ)
    (hφ : IsStationaryDist T φ) (μ : S → ℝ) (hμ : IsProbVec μ) (f : S → ℝ) :
    ConvInProb (Ω := fun N => Fin N → S)
      (fun N s => (if h : 0 < N then μ (s ⟨0, h⟩) else 1) *
        ∏ i : Fin N, if h : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, h⟩) else 1)
      (fun N s => (∑ i, f (s i)) / N) (∑ x, φ x * f x) := by sorry

end InterferenceDecision
