-- Prove2me | Theorems.hex_cf.hex_bc.Thm_ProperEqExtensive_Sec3_doubly_exp_example
-- name    : ProperEqExtensive.Sec3.doubly_exp_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:43:53.108473+00:00
-- url     : https://prove2.me/theorems/cfbc3698-481a-5565-b77f-58f0813721fb
-- title:
--   Doubly exponentially small coordinates in an $\varepsilon$-proper best response on the hypercube
-- statement:
--   Let $D=d+1\ge1$ and consider the hypercube strategy set $S=\{0,1\}^{D}\subset\mathbb R^{D}$ with the utility vector
--
--   $$u=-(1,2,4,\dots,2^{D-1}),\qquad \langle u,s\rangle=-\sum_{i=1}^{D}2^{i-1}s[i].$$
--
--   Let $x$ be any $\tfrac12$-proper best response to $u$ on $S$ (Definition 3.1): $x=\sum_{s\in S}w(s)\,s$ for a full-support probability distribution $w$ on $S$ such that $\langle u,s\rangle<\langle u,s'\rangle$ implies $w(s)\le\tfrac12\,w(s')$. Then the last coordinate of $x$ is positive but doubly exponentially small:
--
--   $$0<x[D]\le\frac{2^{D-1}}{2^{2^{D-1}}}.$$
--
--   This is the example in the introduction of Section 3 of the paper. Every vertex with $s[D]=1$ is strictly worse than all $2^{D-1}$ vertices with $s[D]=0$, so its weight is at most $2^{-2^{D-1}}$ times the weight of the best vertex. Hence even for a constant $\varepsilon$, an $\varepsilon$-proper best response over an exponentially large vertex set can require exponentially many bits. This is why the paper represents strategies symbolically, or bounds the bit size through the sequence-form polytope.
--
--   **Formalization Note** The cube is written as the image of the 0/1 vectors `hcVec b` for `b : Fin (d+1) → Bool`, and the last coordinate is `Fin.last d`, so the bound reads $2^d/2^{2^d}$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 3 introduction, p. 7 (PDF p. 9): 'take ε=1/2, S={0,1}^d and u=−(1,2,4,…,2^{d−1}) … 0<x*[d]≤2^{d−1}/2^{2^{d−1}} in any ε-proper best response'; Definition 3.1.

import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec3

theorem doubly_exp_example (d : ℕ) (x : Fin (d + 1) → ℝ)
    (hx : IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
      (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) x) :
    0 < x (Fin.last d) ∧ x (Fin.last d) ≤ (2 : ℝ) ^ d / (2 : ℝ) ^ (2 ^ d) := by sorry

end ProperEqExtensive.Sec3
