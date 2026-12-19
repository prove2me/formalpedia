-- Prove2me | Theorems.hex_cc.hex_d2.Thm_ProperEqExtensive_Sec1_hypercube_properBR_direct_general
-- name    : ProperEqExtensive.Sec1.hypercube_properBR_direct_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:40:23.406916+00:00
-- url     : https://prove2.me/theorems/ccd2df34-ea33-53ee-a470-d48f3be8cfa6
-- title:
--   Explicit proper best response on the hypercube for arbitrary utilities (direct construction)
-- statement:
--   This is the polynomial-time proper best response on the hypercube for an arbitrary utility vector, with the explicit parameter $\hat\epsilon=\theta^{4\cdot2^d}$ coming from the direct mass-shifting construction.
--
--   Let $u\in\mathbb R^d$ be arbitrary, and let $\tau$ be a permutation of $[d]$ that sorts the coordinates by absolute utility, so that $|u[\tau(1)]|\le|u[\tau(2)]|\le\dots\le|u[\tau(d)]|$. Let $\epsilon>0$ and let $\theta\in(0,\tfrac12]$ satisfy $2^d\theta\le\epsilon$. Put $\hat\epsilon=\theta^{4\cdot2^d}$, and define $x\in[0,1]^d$ by
--   $$
--   x[k]=\begin{cases}1-\hat\epsilon^{\,\tau^{-1}(k)}, & u[k]>0,\\ \hat\epsilon^{\,\tau^{-1}(k)}, & u[k]\le 0.\end{cases}
--   $$
--   **Claim.** $x$ is an $\epsilon$-proper best response to $u$ on the hypercube $\{0,1\}^d$. That is, $x$ is the mean of a full-support distribution $\lambda$ on $\{0,1\}^d$ such that $\langle u,s\rangle<\langle u,s'\rangle$ implies $\lambda(s)\le\epsilon\,\lambda(s')$.
--
--   The source reduces to the sorted, nonpositive case "by symmetry" and remarks that the algorithm "only needs to sort the indices $i\in[d]$, then output the vector as defined in (1), which can be done efficiently". This statement is that remark, with the explicit doubly-exponentially small $\hat\epsilon$ of the direct construction.
--
--   **Formalization Note** Coordinates are 0-based, so $\tau^{-1}(k)$ is written `(τ.symm k).val + 1`. The vertex set is the image of `Fin d → Bool` in $\mathbb R^d$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.1 'Special case: the hypercube', PDF pp. 4-5: 'By symmetry, we may assume without loss of generality that the entries of u are sorted and all nonpositive', equation (1), and 'the algorithm only needs to sort the indices i in [d], then output the vector as defined in (1)'.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec1

open ProperEqExtensive

theorem hypercube_properBR_direct_general {d : ℕ} (u : Fin d → ℝ) (τ : Equiv.Perm (Fin d))
    (hτ : ∀ i j : Fin d, i ≤ j → |u (τ i)| ≤ |u (τ j)|) (ε θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hθε : θ * 2 ^ d ≤ ε) :
    IsEpsProperBRVert (Finset.univ.image (fun b : Fin d → Bool => fun i => if b i then (1 : ℝ) else 0))
      u ε (fun k => if 0 < u k then 1 - (θ ^ (4 * 2 ^ d)) ^ ((τ.symm k).val + 1) else (θ ^ (4 * 2 ^ d)) ^ ((τ.symm k).val + 1)) := by sorry

end ProperEqExtensive.Sec1
