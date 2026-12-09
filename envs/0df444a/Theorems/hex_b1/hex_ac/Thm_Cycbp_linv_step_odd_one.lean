-- Prove2me | Theorems.hex_b1.hex_ac.Thm_Cycbp_linv_step_odd_one
-- name    : Cycbp.linv_step_odd_one
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:42:30.680663+00:00
-- url     : https://prove2.me/theorems/b1acdd2f-ffc9-56e2-9455-1e7f6b2968f4
-- title:
--   Step of the edge invariant from time $1$ to time $2$ for pairs of odd index sum
-- statement:
--   For natural numbers $k,i,a,c$ write $b=k-1$ and let $\mathcal L_k(i;a,c)$ (`LInv k i a c`) be the following edge invariant, with $\Sigma_k=\{\alpha(k-2)+\beta k:\alpha,\beta\in\mathbb N\}$:
--
--   1. if $a+c$ is odd, then $b^i-(a-c)\in\Sigma_k$ and $b^i+(a-c)\in\Sigma_k$;
--   2. if $a+c$ is even, then there are $\lambda,\mu,\beta,\delta\in\mathbb N$ and integers $\alpha,\gamma\ge -1$ with $\lambda+\mu+1\le b^{\,i-1}$ (exponent in truncated natural subtraction, so $b^0=1$ when $i=0$), $a=\lambda b-\alpha(k-2)-\beta k$ and $c=\mu b-\gamma(k-2)-\delta k$.
--
--   A path function (`IsPathFn G m f x y`) is a map $f:\mathbb N\to V$ such that $m\ge 1$, $f(0)=x$, $f(m-1)=y$, $f(0),\dots,f(m-1)$ are pairwise distinct and $f(t)f(t+1)$ is an edge of $G$ for every $t+1<m$; that is, a simple path on $m$ vertices (of length $m-1$) from $x$ to $y$.
--
--   Index the vertex set $\{0,1,\dots,\ell+2\}$ as in the graph $P^\Delta_\ell$: vertex $j\le\ell$ has index $\pi(j)=j$, vertex $\ell+1$ has index $0$ and vertex $\ell+2$ has index $\ell$. Let $k\ge 4$ be even and $\ell\ge k-1$, and let $H$ be any graph on $\{0,\dots,\ell+2\}$ such that
--
--   1. every edge $uv$ of $H$ satisfies $\mathcal L_k(1;\pi(u),\pi(v))$;
--   2. every edge $uv$ of $H$ with $\pi(u)+\pi(v)$ even has both ends in $\{0,\ \ell+1,\ k-2\}$.
--
--   If $f$ is a path function of $H$ on $k$ vertices from $x$ to $y$ and $\pi(x)+\pi(y)$ is odd, then
--   $$
--   \mathcal L_k(2;\,\pi(x),\,\pi(y)).
--   $$
--
--   The invariant $\mathcal L_k$ is the tool of the lower-bound construction for even $k$ (the graph $P^\Delta_\ell$): it controls which index pairs can be edges of the process at time $i$, and plays the role of the paper's Lemmas 5.2–5.4 in the Lean proof of Theorem 1.2. This lemma covers the odd-sum new edges of the second round, where $H$ is the graph after one round on $P^\Delta_\ell$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD
import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem linv_step_odd_one {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ)
    {H : SimpleGraph (Fin (ℓ + 3))} {f : ℕ → Fin (ℓ + 3)} {x y : Fin (ℓ + 3)}
    (hf : IsPathFn H k f x y)
    (hinv : ∀ u v, H.Adj u v → LInv k 1 (pidx ℓ u) (pidx ℓ v))
    (htri : ∀ u v, H.Adj u v → Even (pidx ℓ u + pidx ℓ v) →
      (u.val = 0 ∨ u.val = ℓ + 1 ∨ u.val = k - 2) ∧ (v.val = 0 ∨ v.val = ℓ + 1 ∨ v.val = k - 2))
    (ho : ¬ Even (pidx ℓ x + pidx ℓ y)) :
    LInv k 2 (pidx ℓ x) (pidx ℓ y) := by sorry

end Cycbp
