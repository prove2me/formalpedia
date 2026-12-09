-- Prove2me | Theorems.hex_c2.hex_c4.Thm_Cycbp_inSig_of_gt_even
-- name    : Cycbp.inSig_of_gt_even
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:41:55.094841+00:00
-- url     : https://prove2.me/theorems/c2c44ca1-f65d-53ab-9c34-39dfc1c426c0
-- title:
--   Every even integer above $k^2/2-3k+2$ is a nonnegative combination of $k-2$ and $k$ ($k$ even)
-- statement:
--   Let $\Sigma_k=\{\alpha(k-2)+\beta k:\ \alpha,\beta\in\mathbb N\}\subseteq\mathbb Z$ (membership is `InSig k X`). Let $k\ge 4$ be even and let $X$ be an even integer with $k^2-6k+4<2X$, that is, $X>k^2/2-3k+2$. Then $X\in\Sigma_k$: there are $\alpha,\beta\in\mathbb N$ with
--   $$
--   X=\alpha(k-2)+\beta k .
--   $$
--
--   For even $k$ the number $F'=k^2/2-3k+2$ is the largest even integer outside $\Sigma_k$. This support lemma is used in the inductive step of the edge invariant for the lower bound in the even case of Theorem 1.2 of the paper.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester

namespace Cycbp

theorem inSig_of_gt_even {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ} (hXe : Even X)
    (hX : (k : ℤ) ^ 2 - 6 * k + 4 < 2 * X) : InSig k X := by sorry

end Cycbp
