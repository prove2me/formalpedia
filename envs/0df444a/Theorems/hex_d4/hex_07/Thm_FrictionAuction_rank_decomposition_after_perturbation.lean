-- Prove2me | Theorems.hex_d4.hex_07.Thm_FrictionAuction_rank_decomposition_after_perturbation
-- name    : FrictionAuction.rank_decomposition_after_perturbation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:35.182395+00:00
-- url     : https://prove2.me/theorems/d407c008-8c91-5f86-bbb7-46f885309227
-- title:
--   Decomposition of demand ranks after a directional update
-- statement:
--   Let $X$ be the positive support of a nonnegative direction $d$ at nonnegative prices $p$. Choose any $A\subseteq X$ and $B\subseteq M\setminus X$. For every sufficiently small positive step, writing $r=p+\varepsilon d$, the aggregate ranks satisfy
--   $$\check\rho(A\cup B;r)=\check\rho(A;r)+\check\rho(B;p),\qquad
--   \hat\rho(A\cup B;r)=\check\rho(A;r)+\hat\rho(B;p).$$
--
--   The formulas isolate the rank contribution of the inactive goods at their original prices.
-- source:
--   Oki and Sato, arXiv:2604.10563v3, Proposition 3.8(ii), pp. 11–12, https://arxiv.org/pdf/2604.10563v3

import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market
open FrictionAuction Finset

theorem FrictionAuction.rank_decomposition_after_perturbation {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ A B : Finset M,
      A ⊆ posSupp d → B ⊆ univ \ posSupp d →
      rankMinTot mk (A ∪ B) (p + e • d) = rankMinTot mk A (p + e • d) + rankMinTot mk B p ∧
      rankMaxTot mk (A ∪ B) (p + e • d) = rankMinTot mk A (p + e • d) + rankMaxTot mk B p := by sorry
