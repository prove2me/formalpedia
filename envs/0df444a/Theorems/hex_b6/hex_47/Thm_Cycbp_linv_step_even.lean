-- Prove2me | Theorems.hex_b6.hex_47.Thm_Cycbp_linv_step_even
-- name    : Cycbp.linv_step_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:41:31.596381+00:00
-- url     : https://prove2.me/theorems/b647e8eb-5f59-5dd0-b1b0-db27b00c11fe
-- title:
--   Inductive step of the edge invariant for pairs of even index sum ($k$ even)
-- statement:
--   For natural numbers $k,i,a,c$ write $b=k-1$ and let $\mathcal L_k(i;a,c)$ (`LInv k i a c`) be the following edge invariant, with $\Sigma_k=\{\alpha(k-2)+\beta k:\alpha,\beta\in\mathbb N\}$:
--
--   1. if $a+c$ is odd, then $b^i-(a-c)\in\Sigma_k$ and $b^i+(a-c)\in\Sigma_k$;
--   2. if $a+c$ is even, then there are $\lambda,\mu,\beta,\delta\in\mathbb N$ and integers $\alpha,\gamma\ge -1$ with $\lambda+\mu+1\le b^{\,i-1}$ (exponent in truncated natural subtraction, so $b^0=1$ when $i=0$), $a=\lambda b-\alpha(k-2)-\beta k$ and $c=\mu b-\gamma(k-2)-\delta k$.
--
--   Let $k\ge 4$ be even, $i\ge 1$, and let $j:\mathbb N\to\mathbb N$ be a sequence such that $\mathcal L_k(i;j_t,j_{t+1})$ holds for every $t$ with $t+1<k$ (that is, for the $k-1$ consecutive pairs of $j_0,\dots,j_{k-1}$). If $j_0+j_{k-1}$ is even, then
--   $$
--   \mathcal L_k(i+1;\,j_0,\,j_{k-1}).
--   $$
--
--   The invariant $\mathcal L_k$ is the tool of the lower-bound construction for even $k$ (the graph $P^\Delta_\ell$): it controls which index pairs can be edges of the process at time $i$, and plays the role of the paper's Lemmas 5.2–5.4 in the Lean proof of Theorem 1.2. This lemma is the step for a new edge whose end indices have even sum: the $j_t$ are the indices along a $k$-vertex path in the graph at time $i$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem linv_step_even {k i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hi : 1 ≤ i) (j : ℕ → ℕ)
    (hj : ∀ t, t + 1 < k → LInv k i (j t) (j (t + 1))) (he : Even (j 0 + j (k - 1))) :
    LInv k (i + 1) (j 0) (j (k - 1)) := by sorry

end Cycbp
