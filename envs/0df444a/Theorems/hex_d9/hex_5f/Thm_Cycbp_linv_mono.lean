-- Prove2me | Theorems.hex_d9.hex_5f.Thm_Cycbp_linv_mono
-- name    : Cycbp.linv_mono
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:41:13.692553+00:00
-- url     : https://prove2.me/theorems/d95fa27f-28db-56ba-abb6-69ac57e416fe
-- title:
--   The edge invariant $\mathcal L_k(i;a,c)$ is monotone in the time $i$
-- statement:
--   For natural numbers $k,i,a,c$ write $b=k-1$ and let $\mathcal L_k(i;a,c)$ (`LInv k i a c`) be the following edge invariant, with $\Sigma_k=\{\alpha(k-2)+\beta k:\alpha,\beta\in\mathbb N\}$:
--
--   1. if $a+c$ is odd, then $b^i-(a-c)\in\Sigma_k$ and $b^i+(a-c)\in\Sigma_k$;
--   2. if $a+c$ is even, then there are $\lambda,\mu,\beta,\delta\in\mathbb N$ and integers $\alpha,\gamma\ge -1$ with $\lambda+\mu+1\le b^{\,i-1}$ (exponent in truncated natural subtraction, so $b^0=1$ when $i=0$), $a=\lambda b-\alpha(k-2)-\beta k$ and $c=\mu b-\gamma(k-2)-\delta k$.
--
--   Let $k\ge 4$ and $i,a,c\in\mathbb N$. If $\mathcal L_k(i;a,c)$ holds then so does $\mathcal L_k(i+1;a,c)$:
--   $$
--   \mathcal L_k(i;a,c)\ \Longrightarrow\ \mathcal L_k(i+1;a,c).
--   $$
--
--   The invariant $\mathcal L_k$ is the tool of the lower-bound construction for even $k$ (the graph $P^\Delta_\ell$): it controls which index pairs can be edges of the process at time $i$, and plays the role of the paper's Lemmas 5.2–5.4 in the Lean proof of Theorem 1.2. This monotonicity handles edges that are already present at the previous time.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv

namespace Cycbp

theorem linv_mono {k i a c : ℕ} (hk : 4 ≤ k) (h : LInv k i a c) : LInv k (i + 1) a c := by sorry

end Cycbp
