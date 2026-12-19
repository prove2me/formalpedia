-- Prove2me | Theorems.hex_4a.hex_63.Thm_ProperEqExtensive_L41_floor_bound
-- name    : ProperEqExtensive.L41.floor_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:02:48.653259+00:00
-- url     : https://prove2.me/theorems/4a63a515-e743-5d89-8fbd-35b02864f8c5
-- title:
--   Lemma 4.1 floor: $x\ge\frac12\hat\varepsilon^{k}$, $k<d$, $\varepsilon\le2/3$ $\Rightarrow$ $x\ge(\varepsilon/2)^d$
-- statement:
--   Let $0<\varepsilon\le\tfrac23$ and $\hat\varepsilon=\min\{\varepsilon/2,\,1/3\}$. Let $k,d\in\mathbb N$ with $k\le d-1$. If
--
--   $$x\ \ge\ \tfrac12\,\hat\varepsilon^{\,k},$$
--
--   then $\hat\varepsilon=\varepsilon/2$ and
--
--   $$x\ \ge\ \Bigl(\frac\varepsilon2\Bigr)^{d}.$$
--
--   This is the floor guarantee of Lemma 4.1: the constructed $\varepsilon$-sequentially proper best response satisfies $x[\sigma]\ge(\varepsilon/2)^d$ for every sequence $\sigma$. In the proof each entry has the form $\hat\varepsilon^{k}-\sum_{k'\in S}\hat\varepsilon^{k'}\ge\frac12\hat\varepsilon^{k}$, where $k=k(\sigma)\le d-1$ is the index of a sequence in the ordering of the $d$ sequences. The hypothesis $\varepsilon\le2/3$ is exactly what makes $\hat\varepsilon=\varepsilon/2$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 4.1 (statement: x[σ] ≥ (ε/2)^d, ε ∈ (0, 2/3]) and its proof (ε̂ = min{ε/2, 1/3}), p. 10 (PDF p. 12).

import Mathlib

namespace ProperEqExtensive.L41

theorem floor_bound (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 2 / 3) (k d : ℕ) (hk : k + 1 ≤ d) (x : ℝ)
    (hx : (min (ε / 2) (1 / 3)) ^ k / 2 ≤ x) :
    min (ε / 2) (1 / 3) = ε / 2 ∧ (ε / 2) ^ d ≤ x := by sorry

end ProperEqExtensive.L41
