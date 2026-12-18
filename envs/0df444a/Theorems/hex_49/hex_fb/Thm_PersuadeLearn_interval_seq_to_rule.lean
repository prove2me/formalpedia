-- Prove2me | Theorems.hex_49.hex_fb.Thm_PersuadeLearn_interval_seq_to_rule
-- name    : PersuadeLearn.interval_seq_to_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:39:44.47749+00:00
-- url     : https://prove2.me/theorems/49fb30d2-6a05-5f01-92c2-62ba3cf4fda3
-- title:
--   An interval mass-elimination policy is induced by an interval stopping rule
-- statement:
--   Let $X_1, X_2, \dots$ be the Markovian belief martingale on $[0,1]$ with $X_1\sim\mu_1$ and transition kernels $\sigma_t$, and let $T\in\mathbb N\cup\{\infty\}$ be the horizon. Suppose $(\mu_t,\nu_t)_{t=1}^T$ is a feasible mass-elimination sequence,
--
--   $$\mu_1 \text{ the initial law},\qquad \nu_t\le\mu_t,\qquad \int x\,d\nu_t\ge l\,|\nu_t|,\qquad \mu_{t+1}=\sigma_t\circ(\mu_t-\nu_t),$$
--
--   which is moreover an *interval policy*: every $\nu_t$ is an interval measure of $\mu_t$, i.e. there are $a_t\le b_t$ with $\nu_t=\mu_t$ on $(a_t,b_t)$, $\nu_t=0$ off $[a_t,b_t]$ and $\int x\,d\nu_t = l\,|\nu_t|$.
--
--   Then there is an interval stopping rule $\tau$ (Definition 3) that satisfies the incentive constraint (1) and induces exactly this sequence: for every period $t$ of the horizon, the law of $X_t$ on $\{\tau\ge t\}$ is $\mu_t$ and the law of $X_t$ on $\{\tau = t\}$ is $\nu_t$.
--
--   This is the statement after Definition 3 that an interval sequence of eliminated masses "induces an almost surely unique interval stopping rule"; it converts interval policies of the mass-elimination problem back into stopping rules of the original problem (2).
-- source:
--   Arieli, Babichenko, Shaiderman, Shi, Persuading while Learning, arXiv:2407.13964v1, Section 2.5.2, p. 13 (paragraph after Definition 3), together with the proof of Lemma 1, p. 31.

import Mathlib
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

theorem interval_seq_to_rule (l : ℝ) (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁]
    (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞)
    (μ ν : ℕ → Measure Belief) (h : IsFeasibleSeq l μ₁ σ T μ ν) (hI : IsIntervalSeq l T μ ν) :
    ∃ τ, IsIntervalRule l μ₁ σ T τ ∧ IsFeasibleRule l μ₁ σ T τ ∧
      ∀ t, InHorizon T t → contLaw μ₁ σ τ t = μ t ∧ stopLaw μ₁ σ τ t = ν t := by sorry

end PersuadeLearn
