-- Prove2me | Theorems.hex_cc.hex_4c.Thm_Cycbp_pd_linv
-- name    : Cycbp.pd_linv
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:42:42.868825+00:00
-- url     : https://prove2.me/theorems/cc4c1e88-a1b3-551e-9270-2a9ac380b812
-- title:
--   Every edge of the $C_k$-process on $P^\Delta_\ell$ at time $i\ge1$ satisfies the edge invariant
-- statement:
--   Let $P^\Delta_\ell$ (`PD ℓ`) be the \"path with a triangle\" on the $\ell+3$ vertices $0,1,\dots,\ell+2$: vertex $j\le \ell$ is $v_j$, vertex $\ell+1$ is $w_0$ and vertex $\ell+2$ is $w_\ell$. Each vertex has an index $\pi(x)$ (`pidx ℓ x`): $\pi(v_j)=j$, $\pi(w_0)=0$, $\pi(w_\ell)=\ell$. Two distinct vertices are adjacent iff their indices differ by exactly $1$ or both indices are $0$; so $P^\Delta_\ell$ is the path $v_0v_1\cdots v_\ell$ together with $w_0$ joined to $v_0,v_1$ and $w_\ell$ joined to $v_{\ell-1}$.
--
--   Here the $C_k$-bootstrap process started from a graph $G$ is the sequence $G_0=G$, $G_{i+1}=G_i$ plus every pair $xy$ of distinct vertices joined in $G_i$ by a simple path on exactly $k$ vertices (so that adding $xy$ completes a copy of $C_k$); $G_i$ is the graph after $i$ rounds (`proc k G i`).
--
--   For natural numbers $k,i,a,c$ write $b=k-1$ and let $\mathcal L_k(i;a,c)$ (`LInv k i a c`) be the following edge invariant, with $\Sigma_k=\{\alpha(k-2)+\beta k:\alpha,\beta\in\mathbb N\}$:
--
--   1. if $a+c$ is odd, then $b^i-(a-c)\in\Sigma_k$ and $b^i+(a-c)\in\Sigma_k$;
--   2. if $a+c$ is even, then there are $\lambda,\mu,\beta,\delta\in\mathbb N$ and integers $\alpha,\gamma\ge -1$ with $\lambda+\mu+1\le b^{\,i-1}$ (exponent in truncated natural subtraction, so $b^0=1$ when $i=0$), $a=\lambda b-\alpha(k-2)-\beta k$ and $c=\mu b-\gamma(k-2)-\delta k$.
--
--   Let $k\ge 4$ be even, $\ell\ge k-1$ and $i\ge 1$. If $xy$ is an edge of $G_i$, the graph after $i$ rounds of the $C_k$-process started from $P^\Delta_\ell$, then
--   $$
--   \mathcal L_k(i;\,\pi(x),\,\pi(y)).
--   $$
--
--   This is the main invariant of the lower-bound construction for even $k$; it plays the role of the paper's Lemmas 5.2–5.4 in the Lean proof of Theorem 1.2, and is used to show that the pair $v_\ell w_\ell$ is still missing at time $r-1$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_c7.hex_56.Def_FMS1_Even_Lower_PD
import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv

namespace Cycbp

theorem pd_linv {k ℓ i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k - 1 ≤ ℓ) (hi : 1 ≤ i)
    {x y : Fin (ℓ + 3)} (h : (proc k (PD ℓ) i).Adj x y) :
    LInv k i (pidx ℓ x) (pidx ℓ y) := by sorry

end Cycbp
