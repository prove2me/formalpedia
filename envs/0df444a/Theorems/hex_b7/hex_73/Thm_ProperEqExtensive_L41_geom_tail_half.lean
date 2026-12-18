-- Prove2me | Theorems.hex_b7.hex_73.Thm_ProperEqExtensive_L41_geom_tail_half
-- name    : ProperEqExtensive.L41.geom_tail_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:42:19.780665+00:00
-- url     : https://prove2.me/theorems/b77314a7-c235-5002-8dbb-7110ae41c11b
-- title:
--   Geometric tail estimate in the proof of Lemma 4.1
-- statement:
--   Let $0\le\hat\varepsilon\le 1/3$, let $k\in\mathbb N$, and let $S$ be a finite set of natural numbers all larger than $k$. Then
--
--   $$\hat\varepsilon^{\,k}-\sum_{k'\in S}\hat\varepsilon^{\,k'}\ \ge\ \hat\varepsilon^{\,k}-\frac{\hat\varepsilon^{\,k+1}}{1-\hat\varepsilon}\ \ge\ \frac12\,\hat\varepsilon^{\,k}.$$
--
--   This is the estimate in the proof of Lemma 4.1. There every coordinate of the constructed sequence-form strategy has the form $\hat\varepsilon^{k}-\sum_{k'\in S}\hat\varepsilon^{k'}$ with $S\subseteq\{k+1,k+2,\dots\}$. The estimate shows the strategy is fully mixed and lies within a factor $2$ of its leading term, which yields the ratio $x^*[\sigma]\le 2\hat\varepsilon\,x^*[\sigma']$ between sequences with different values $u^*$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 4.1, p. 10 (PDF p. 12): 'ε̂^k − Σ_{k'∈S} ε̂^{k'} ≥ ε̂^k − ε̂^{k+1}/(1−ε̂) ≥ ½ ε̂^k > 0 for ε̂ ≤ 1/3'.

import Mathlib

namespace ProperEqExtensive.L41

theorem geom_tail_half (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 3) (k : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, k < j) : θ ^ k / 2 ≤ θ ^ k - ∑ j ∈ S, θ ^ j := by sorry

end ProperEqExtensive.L41
