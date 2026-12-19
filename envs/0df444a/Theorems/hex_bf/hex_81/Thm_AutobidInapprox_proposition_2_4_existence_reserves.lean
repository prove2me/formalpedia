-- Prove2me | Theorems.hex_bf.hex_81.Thm_AutobidInapprox_proposition_2_4_existence_reserves
-- name    : AutobidInapprox.proposition_2_4_existence_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:50:28.891958+00:00
-- url     : https://prove2.me/theorems/bf817994-eb79-5187-8524-77bd0d64e313
-- title:
--   Proposition 2.4 with reserve prices: autobidding equilibria exist under item reserves
-- statement:
--   This extends the existence half of Proposition 2.4 to instances with reserve prices on the items (Remark 2.2).
--
--   **Setting.** Consider $n$ autobidders and $k$ items, each sold in a separate second-price auction with a reserve price $r_j \ge 0$; $r_j = 0$ means no reserve. Values satisfy $v_{ij}\ge0$, and multipliers are capped at $M\ge1$. A winner of item $j$ pays per unit
--   $$
--   p_{ij} = \max\Big\{r_j,\ \max_{i'\ne i} m_{i'}v_{i'j}\Big\},
--   $$
--   the larger of the reserve and the highest competing bid.
--
--   **Statement.** There exist multipliers $\boldsymbol m\in[1,M]^n$ and an allocation $\boldsymbol x\in[0,1]^{n\times k}$ forming an autobidding equilibrium with reserve prices:
--
--   1. $x_{ij}>0$ only if $i$ has a highest bid on $j$ and $m_iv_{ij}\ge r_j$;
--   2. $\sum_i x_{ij}\le1$, and an item is left partly unsold only if $r_j>0$ and every highest bid is at most $r_j$;
--   3. every autobidder satisfies its RoS constraint $\sum_jx_{ij}p_{ij}\le\sum_jx_{ij}v_{ij}$;
--   4. if $m_i<M$, the RoS constraint of $i$ is tight.
--
--   **Role.** Remark 2.2 treats a reserve price as a fictitious bidder with a fixed bid, and the reserve price gadget of Appendix B simulates reserves inside plain instances. This result shows directly that equilibria with item reserve prices always exist. It generalizes [Proposition 2.4](p2m:theorem/209e0ad4-0046-5d74-99a7-4eaf84bfb471), the case $r\equiv0$.
--
--   **Formalization Note.** The instance is `Valid` (nonnegative values, reserves and signals; `M ≥ 1`), and all bidder-specific signals are zero, so the reserve faced by every bidder on item $j$ is $r_j$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Proposition 2.4 and Remark 2.2 (p. 8), Definition 2.1

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Proposition 2.4 with reserve prices** (arXiv:2602.09110v1, Proposition 2.4 and Remark 2.2,
p. 8). Every instance of parallel second-price auctions with item reserve prices `r_j ≥ 0` (and no
bidder-specific signals), nonnegative values and multiplier cap `M ≥ 1`, has an autobidding
equilibrium (Definition 2.1 with the reserve prices of Remark 2.2). -/
theorem proposition_2_4_existence_reserves {N S : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hV : I.Valid) (hsig : ∀ i j, I.signal i j = 0) :
    ∃ (m : N → ℝ) (x : N → S → ℝ), I.IsEquilibrium m x := by
  sorry

end AutobidInapprox
