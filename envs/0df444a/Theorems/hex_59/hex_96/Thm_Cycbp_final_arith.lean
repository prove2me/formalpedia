-- Prove2me | Theorems.hex_59.hex_96.Thm_Cycbp_final_arith
-- name    : Cycbp.final_arith
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:43:06.66995+00:00
-- url     : https://prove2.me/theorems/5996429b-cfa4-5d32-90a9-f59f61270f48
-- title:
--   Closing arithmetic of the even-case lower bound: no admissible representation of $\ell$
-- statement:
--   Let $k\ge 4$ be even, let $M,\lambda,\beta\in\mathbb N$ and $\alpha,\ell\in\mathbb Z$ with $\alpha\ge -1$ and $\lambda\le M$. Then the two equations
--   $$
--   2\ell=(k-1)(2M+1)+5k-5-k^2,\qquad \ell=\lambda(k-1)-\alpha(k-2)-\beta k
--   $$
--   cannot both hold.
--
--   This support lemma is the final arithmetic step of the lower bound for even $k$ in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó: with $(k-1)^{r-2}=2M+1$, it shows that the index $\ell$ of $v_\ell$ and $w_\ell$ does not admit the representation that the edge invariant would require if $v_\ell w_\ell$ were an edge at time $r-1$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem final_arith {k M lam bet : ℕ} {alp ell : ℤ} (hk : 4 ≤ k) (heven : Even k)
    (halp : -1 ≤ alp) (hlam : lam ≤ M)
    (hell : 2 * ell = ((k : ℤ) - 1) * (2 * M + 1) + 5 * k - 5 - (k : ℤ) ^ 2)
    (hrep : ell = lam * ((k : ℤ) - 1) - alp * ((k : ℤ) - 2) - bet * k) : False := by sorry

end Cycbp
