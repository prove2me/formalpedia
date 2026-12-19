-- Prove2me | Theorems.hex_c4.hex_61.Thm_ProperEqExtensive_Sec5_singlyExp_not_proper
-- name    : ProperEqExtensive.Sec5.singlyExp_not_proper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:55:26.607302+00:00
-- url     : https://prove2.me/theorems/c461b194-c50e-581a-aa46-c4084b62c770
-- title:
--   Singly exponentially small $\hat\epsilon$ does not give $\tfrac12$-proper best responses
-- statement:
--   A singly exponentially small perturbation $\hat\epsilon$ satisfies the coordinate-level proper condition but does not give an $\epsilon$-proper best response, even for $\epsilon=1/2$.
--
--   Consider the hypercube $X=[0,1]^{d+1}=\operatorname{conv}\{0,1\}^{d+1}$ and the utility vector $u\in\mathbb R^{d+1}$ with $u[i]=-2^{i}$ for $i=0,\dots,d$. Let $p\in\mathbb N$, put $\hat\epsilon=2^{-p}$, and let
--
--   $$
--   x=(\hat\epsilon,\hat\epsilon^{2},\dots,\hat\epsilon^{\,d+1}),
--   $$
--
--   the point of equation (1) of the source. If $d+p(d+1)<2^{d}$, then:
--
--   1. $x$ satisfies the coordinate-level condition (2) with parameter $\hat\epsilon$: for all $i,j$, if $u[i]<u[j]$ then $x[i]\le\hat\epsilon\,x[j]$;
--   2. $x$ is **not** a $\tfrac12$-proper best response to $u$ (Definition 3.1): no full-support distribution $\lambda$ on $\{0,1\}^{d+1}$ with mean $x$ satisfies $\lambda(s)\le\tfrac12\lambda(s')$ whenever $\langle u,s\rangle<\langle u,s'\rangle$.
--
--   For every fixed $p$, the hypothesis $d+p(d+1)<2^d$ holds for all large $d$. So for each polynomial bit length of $\hat\epsilon$ there are games in which condition (2) with $\hat\epsilon$ does not make $x$ an $\epsilon$-proper best response, even for the constant $\epsilon=1/2$. This is the observation after Theorem 5.7 of the source: the $\hat\epsilon$ produced by Lemma 5.3 is only singly exponentially small, while Theorem 4.2 needs $\hat\epsilon$ doubly exponentially smaller than $\epsilon$, "as we discussed in Section 3, representing an $\epsilon$-proper best response even with $\epsilon=1/2$ constant could require exponentially many bits." (See also item 4 at the end of Section 1.1.)
--
--   **Formalization Note** Definition 3.1 is `IsEpsProperBRVert` over the vertex set $\{0,1\}^{d+1}$ (`hcVec`), as in the platform definition `ProperEqExtensive_Hard`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 5, p. 16 (PDF p. 18), paragraph after the proof of Theorem 5.7; also Section 1.1 eqs. (1)-(2) and item 4, and the Section 3 example (Theorem 3.2 discussion).

import Mathlib
import Definitions.hex_86.hex_42.Def_ProperEqExtensive_Hard

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem singlyExp_not_proper (d p : ℕ) (hd : d + p * (d + 1) < 2 ^ d) :
    (∀ i j : Fin (d + 1), -(2 : ℝ) ^ (i : ℕ) < -(2 : ℝ) ^ (j : ℕ) →
        ((1 / 2 : ℝ) ^ p) ^ ((i : ℕ) + 1) ≤ (1 / 2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p) ^ ((j : ℕ) + 1)) ∧
      ¬ IsEpsProperBRVert (Finset.univ.image (fun b : Fin (d + 1) → Bool => hcVec b))
        (fun i => -(2 : ℝ) ^ (i : ℕ)) (1 / 2) (fun i => ((1 / 2 : ℝ) ^ p) ^ ((i : ℕ) + 1)) := by
  sorry

end ProperEqExtensive.Sec5
