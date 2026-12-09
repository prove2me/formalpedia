-- Prove2me | Theorems.hex_7b.hex_46.Thm_Cycbp_pd_final_adj
-- name    : Cycbp.pd_final_adj
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:44:37.792571+00:00
-- url     : https://prove2.me/theorems/7b46b338-df9e-5879-a7e8-4957d3cf7c0b
-- title:
--   $v_\ell w_\ell$ is an edge of the final graph of the $C_k$-process on $P^\Delta_\ell$ ($\ell\ge k^2$)
-- statement:
--   Let $P^\Delta_\ell$ (`PD ℓ`) be the \"path with a triangle\" on the $\ell+3$ vertices $0,1,\dots,\ell+2$: vertex $j\le \ell$ is $v_j$, vertex $\ell+1$ is $w_0$ and vertex $\ell+2$ is $w_\ell$. Each vertex has an index $\pi(x)$ (`pidx ℓ x`): $\pi(v_j)=j$, $\pi(w_0)=0$, $\pi(w_\ell)=\ell$. Two distinct vertices are adjacent iff their indices differ by exactly $1$ or both indices are $0$; so $P^\Delta_\ell$ is the path $v_0v_1\cdots v_\ell$ together with $w_0$ joined to $v_0,v_1$ and $w_\ell$ joined to $v_{\ell-1}$.
--
--   Here the $C_k$-bootstrap process started from a graph $G$ is the sequence $G_0=G$, $G_{i+1}=G_i$ plus every pair $xy$ of distinct vertices joined in $G_i$ by a simple path on exactly $k$ vertices (so that adding $xy$ completes a copy of $C_k$); $G_i$ is the graph after $i$ rounds (`proc k G i`). The running time $\tau_k(G)$ (`runTime k G`) is the least $i$ with $G_i=G_{i+1}$.
--
--   Let $k\ge 4$ be even and $\ell\ge k^2$, and let $\tau=\tau_k(P^\Delta_\ell)$. Then $v_\ell$ (vertex $\ell$) and $w_\ell$ (vertex $\ell+2$) are adjacent in the final graph $G_\tau$ of the $C_k$-process started from $P^\Delta_\ell$:
--   $$
--   v_\ell w_\ell\in E(G_\tau).
--   $$
--
--   Together with the absence of $v_\ell w_\ell$ at time $r-1$, this gives the lower bound $\tau_k(P^\Delta_\ell)\ge r$ in the even case of Theorem 1.2 of the paper.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present

namespace Cycbp

theorem pd_final_adj {k ℓ : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) :
    (proc k (PD ℓ) (runTime k (PD ℓ))).Adj (pdV ℓ) (pdW ℓ) := by sorry

end Cycbp
