-- Prove2me | Theorems.hex_af.hex_9b.Thm_Cycbp_not_inSig_Fp
-- name    : Cycbp.not_inSig_Fp
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:42:54.792325+00:00
-- url     : https://prove2.me/theorems/af9b6f8e-6af8-548b-8064-197287dfea05
-- title:
--   $k^2/2-3k+2$ is not a nonnegative combination of $k-2$ and $k$ ($k$ even)
-- statement:
--   Let $\Sigma_k=\{\alpha(k-2)+\beta k:\ \alpha,\beta\in\mathbb N\}\subseteq\mathbb Z$ (membership is `InSig k X`). Let $k\ge 4$ be even and let $X$ be the integer with $2X=k^2-6k+4$, i.e. $X=F'=k^2/2-3k+2$. Then
--   $$
--   X\notin\Sigma_k ,
--   $$
--   that is, there are no $\alpha,\beta\in\mathbb N$ with $X=\alpha(k-2)+\beta k$.
--
--   This support lemma supplies the contradiction in the closing arithmetic of the lower bound for even $k$ in the Lean proof of Theorem 1.2 of the paper.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester
import Mathlib.Tactic.LinearCombination

namespace Cycbp

theorem not_inSig_Fp {k : ℕ} (hk : 4 ≤ k) (heven : Even k) {X : ℤ}
    (hX : 2 * X = (k : ℤ) ^ 2 - 6 * k + 4) : ¬ InSig k X := by sorry

end Cycbp
