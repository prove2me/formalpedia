-- Prove2me | Theorems.hex_b5.hex_7c.Thm_Cycbp_linv_step_odd
-- name    : Cycbp.linv_step_odd
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:42:14.434979+00:00
-- url     : https://prove2.me/theorems/b57cd0f0-9a61-5342-81ef-d6546cfb3478
-- title:
--   Inductive step of the edge invariant for pairs of odd index sum, time $i\ge 2$ ($k$ even)
-- statement:
--   For natural numbers $k,i,a,c$ write $b=k-1$ and let $\mathcal L_k(i;a,c)$ (`LInv k i a c`) be the following edge invariant, with $\Sigma_k=\{\alpha(k-2)+\beta k:\alpha,\beta\in\mathbb N\}$:
--
--   1. if $a+c$ is odd, then $b^i-(a-c)\in\Sigma_k$ and $b^i+(a-c)\in\Sigma_k$;
--   2. if $a+c$ is even, then there are $\lambda,\mu,\beta,\delta\in\mathbb N$ and integers $\alpha,\gamma\ge -1$ with $\lambda+\mu+1\le b^{\,i-1}$ (exponent in truncated natural subtraction, so $b^0=1$ when $i=0$), $a=\lambda b-\alpha(k-2)-\beta k$ and $c=\mu b-\gamma(k-2)-\delta k$.
--
--   Let $k\ge 4$ be even, $i\ge 2$, and let $j:\mathbb N\to\mathbb N$ be a sequence such that $\mathcal L_k(i;j_t,j_{t+1})$ holds for every $t$ with $t+1<k$. If $j_0+j_{k-1}$ is odd, then
--   $$
--   \mathcal L_k(i+1;\,j_0,\,j_{k-1}).
--   $$
--
--   The invariant $\mathcal L_k$ is the tool of the lower-bound construction for even $k$ (the graph $P^\Delta_\ell$): it controls which index pairs can be edges of the process at time $i$, and plays the role of the paper's Lemmas 5.2–5.4 in the Lean proof of Theorem 1.2. This lemma is the step for a new edge whose end indices have odd sum, from any time $i\ge 2$; the step from time $1$ to time $2$ is handled separately.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd

namespace Cycbp

namespace StepOdd

end StepOdd

open StepOdd in
theorem linv_step_odd {k i : ℕ} (hk : 4 ≤ k) (heven : Even k) (hi : 2 ≤ i) (j : ℕ → ℕ)
    (hj : ∀ t, t + 1 < k → LInv k i (j t) (j (t + 1))) (ho : ¬ Even (j 0 + j (k - 1))) :
    LInv k (i + 1) (j 0) (j (k - 1)) := by sorry

end Cycbp
