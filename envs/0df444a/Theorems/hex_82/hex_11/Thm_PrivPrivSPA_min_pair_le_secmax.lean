-- Prove2me | Theorems.hex_82.hex_11.Thm_PrivPrivSPA_min_pair_le_secmax
-- name    : PrivPrivSPA.min_pair_le_secmax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:07:25.084724+00:00
-- url     : https://prove2.me/theorems/821196c6-979f-5c25-9362-fc21e76b3862
-- title:
--   Two bidders give a lower bound on the auction price
-- statement:
--   For any finite bid profile $b$ and distinct bidders $i,j$, the second-highest bid satisfies $$\min(b_i,b_j)\leq\operatorname{secmax}(b).$$ In particular, simultaneous positive bids force positive revenue in that realization.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Appendix B, proof of Theorem 4.1, Case 1, p. 30.

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
open PrivPrivSPA

theorem PrivPrivSPA.min_pair_le_secmax {N : ℕ} (b : Fin N → ℝ) (i j : Fin N) (hij : i ≠ j) :
    min (b i) (b j) ≤ secmax b := by sorry
