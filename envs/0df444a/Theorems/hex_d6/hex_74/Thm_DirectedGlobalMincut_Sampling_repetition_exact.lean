-- Prove2me | Theorems.hex_d6.hex_74.Thm_DirectedGlobalMincut_Sampling_repetition_exact
-- name    : DirectedGlobalMincut.Sampling.repetition_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:11:58.993141+00:00
-- url     : https://prove2.me/theorems/d674c218-df24-50e7-bda2-c6ba0b5e1e50
-- title:
--   Independent repetition: failure probability $=(1-p)^R$
-- statement:
--   Exact failure probability of independent repetition.
--
--   Let $\mu$ be a probability distribution on a finite set $\Omega$, and let $\mathrm{good}\subseteq\Omega$ be an event with success probability $p_\mu=\mu(\mathrm{good})$. Draw $R$ independent samples $X_1,\dots,X_R\sim\mu$. Then
--
--   1. $$\Pr[\text{no }X_i\text{ is good}]=(1-p_\mu)^R;$$
--   2. for every real $p\le p_\mu$, $$\Pr[\text{no }X_i\text{ is good}]\le(1-p)^R .$$
--
--   This is the amplification step of Theorem 1.1. If a single sampled arborescence $1$-respects a fixed rooted minimum cut with probability above $1/2$, then $R=O(\log n)$ independent trials all fail with probability at most $2^{-R}$. Part 2 generalizes `repetition_amplification`, which is the case $p=1/2$.
--
--   **Formalization Note** The $R$ independent samples are encoded as tuples $x:\mathrm{Fin}\,R\to\Omega$ with product weight $\prod_i\mu(x_i)$, and probabilities are real numbers obtained via `ENNReal.toReal`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, proof of Theorem 1.1 (p. 3): 'Repeat the above independently O(log n) times'; exact failure probability of independent repetition; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
open Classical

namespace DirectedGlobalMincut.Sampling

theorem repetition_exact {α : Type} [Fintype α] (μ : PMF α) (good : α → Prop) (R : ℕ) :
    ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) =
        (1 - ∑ a, (μ a).toReal * (if good a then 1 else 0)) ^ R ∧
    ∀ p : ℝ, p ≤ ∑ a, (μ a).toReal * (if good a then 1 else 0) →
      ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) ≤
        (1 - p) ^ R := by sorry

end DirectedGlobalMincut.Sampling
