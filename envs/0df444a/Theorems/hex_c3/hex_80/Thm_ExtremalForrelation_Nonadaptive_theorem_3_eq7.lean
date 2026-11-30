-- Prove2me | Theorems.hex_c3.hex_80.Thm_ExtremalForrelation_Nonadaptive_theorem_3_eq7
-- name    : ExtremalForrelation.Nonadaptive.theorem_3_eq7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:46:48.427331+00:00
-- url     : https://prove2.me/theorems/c380271a-a203-4d0d-bbeb-d7b92be9e31c
-- title:
--   Theorem 3, inequality (7): $\|\mu_0-\mu_1\|_{TV}\le 2\binom{q}{r+2}M^{-(r+1)}+2\cdot4^{r+1}q/M$
-- statement:
--   Throughout, $n$ is a multiple of $4$, $m=n/2$ and $M=2^m$.
--
--   Fix a non-adaptive query set $Q\subseteq\mathbb F_2^n$ with $q=|Q|$ points. For a secret bit $s$, let $\mu_s$ be the law of the transcript $(f(x),g(x))_{x\in Q}$ when $(f,g)$ is the hard instance of the construction: $K$ is a uniformly random $m$-dimensional subspace, $\pi$ a uniformly random bijection from the cosets of $K$ to the cosets of $K^\perp$, and $h$ a uniformly random bit function on the cosets of $K$, all independent. Then for every integer $1\le r<m$,
--
--   $$\|\mu_0-\mu_1\|_{TV}\le 2\binom{q}{r+2}M^{-(r+1)}+2\cdot 4^{r+1}\frac{q}{M}.$$
--
--   This is the first half of Theorem 3 of the paper, inequality (7); the query lower bound $2^{n/2-O(\sqrt n)}$ follows from it by choosing $r\approx\sqrt m$. The statement holds even when the right-hand side exceeds $1$.
-- source:
--   Clément Canonne, Kenny Chen, Julian Mestre, The Quantumly Fast and the Classically Forrious, STOC 2027 submission #61 (October 2026), Theorem 3, inequality (7), p. 9; proof in Section 3.7, p. 20. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/61.pdf

import Mathlib
import Definitions.hex_28.hex_e7.Def_ExtremalForrelation_Nonadaptive_Instance

open Classical

namespace ExtremalForrelation.Nonadaptive

theorem theorem_3_eq7 : ∀ n : ℕ, 4 ∣ n → ∀ (Q : Finset (V n)) (r : ℕ), 1 ≤ r → r < n / 2 →
      tv (mu Q 0) (mu Q 1) ≤
        2 * (Nat.choose Q.card (r + 2) : ℝ) * (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) +
          2 * (4 : ℝ) ^ (r + 1) * Q.card / 2 ^ (n / 2) := by sorry

end ExtremalForrelation.Nonadaptive
