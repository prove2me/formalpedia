-- Prove2me | Theorems.hex_97.hex_4c.Thm_ProperEqExtensive_Sec1_hypercube_properBR_direct
-- name    : ProperEqExtensive.Sec1.hypercube_properBR_direct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:35:34.519782+00:00
-- url     : https://prove2.me/theorems/974c4a40-ffb6-56f7-a0a4-6d858008263b
-- title:
--   Direct mass-shifting proof that $(\hat\epsilon,\dots,\hat\epsilon^d)$ is a proper best response on the hypercube
-- statement:
--   This is the introduction's direct, sorting-free construction of a proper best response on the hypercube, made quantitative.
--
--   Let $S=\{0,1\}^d$ and $X=\operatorname{conv}S=[0,1]^d$. Let $u\in\mathbb R^d$ be sorted and nonpositive:
--   $$
--   u[d]\le u[d-1]\le\dots\le u[1]\le 0 .
--   $$
--   A point $x\in X$ is an $\epsilon$-proper best response to $u$ if $x=\mathbb E_{s\sim\lambda}s$ for some full-support distribution $\lambda$ on $S$ such that $\langle u,s\rangle<\langle u,s'\rangle$ implies $\lambda(s)\le\epsilon\,\lambda(s')$.
--
--   **Claim.** Let $\epsilon>0$ and let $\theta\in(0,\tfrac12]$ satisfy $2^d\theta\le\epsilon$. Put $\hat\epsilon=\theta^{4\cdot 2^d}$. Then
--   $$
--   x=(\hat\epsilon,\hat\epsilon^2,\dots,\hat\epsilon^d)
--   $$
--   is an $\epsilon$-proper best response to $u$.
--
--   The source proves this claim (equation (1)) informally. Mass $\hat\epsilon^{\,i}$ goes on $e_i$, and the rest on $\mathbf 0$. Each $e_A$ with $|A|\ge2$ then receives a small mass by shifting along the affine relation $e_A=\mathbf 0+\sum_{i\in A}(e_i-\mathbf 0)$, which keeps the mean fixed. The vertices $e_A$ end up in sorted order with a multiplicative gap of roughly $\hat\epsilon^{2^{-d}}$ between distinct values, so it suffices to take $\hat\epsilon\sim\epsilon^{2^d}$. Here the gap is $\theta=\hat\epsilon^{1/(4\cdot2^d)}$. This gives a second proof of the hypercube proper best response, independent of the extensive-form machinery of Section 4.
--
--   **Formalization Note** `IsEpsProperBRVert V u ε x` is the vertex-distribution form of $\epsilon$-proper best response over the vertex set $V=\{0,1\}^d\subset\mathbb R^d$. Coordinates are indexed by `Fin d`, so coordinate $i$ (0-based) of $x$ is $\hat\epsilon^{\,i+1}$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1 'Special case: the hypercube', PDF pp. 4-5, equation (1) and the mass-shifting argument ('all the vertices e_A can be placed in sorted order ... it suffices to use this construction and then take eps-hat ~ eps^{2^d}'), Figure 1.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

theorem hypercube_properBR_direct {d : ℕ} (u : Fin d → ℝ) (hu0 : ∀ i, u i ≤ 0)
    (hsort : ∀ i j : Fin d, i ≤ j → u j ≤ u i) (ε θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hθε : θ * 2 ^ d ≤ ε) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun i => (θ ^ (4 * 2 ^ d)) ^ (i.val + 1)) := by sorry

end ProperEqExtensive.Sec1
