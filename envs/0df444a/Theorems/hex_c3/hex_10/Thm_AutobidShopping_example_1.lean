-- Prove2me | Theorems.hex_c3.hex_10.Thm_AutobidShopping_example_1
-- name    : AutobidShopping.example_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:17:48.698485+00:00
-- url     : https://prove2.me/theorems/c3103fb5-99fa-5fe3-8553-af367ecbea8e
-- title:
--   Example 1 — GSP and VCG payments in a 3-slot, 2-bidder auction
-- statement:
--   Three slots with $c_1=1$, $c_2=0.7$, $c_3=0.5$; bidder 1 bids $10$ and $8$ on ads $A_1,A_2$, bidder 2 bids $15$ and $6$ on ads $B_1,B_2$. A valid ranking exists and every valid ranking is $B_1,A_1,A_2,B_2$. Under GSP (no self-pricing) slot 1 costs $c_1 b_{A_1}=10$, slot 2 costs $c_2b_{B_2}=4.2$ and slot 3 costs $c_3b_{B_2}=3$, so bidder 1 pays $7.2$ and bidder 2 pays $10$. Under VCG the realized bid-welfare of bidder 1 is $W_{-2}=11$ and of bidder 2 is $W_{-1}=15$; $W^{opt}_{-2}=15.6$ and $W^{opt}_{-1}=19.2$, so bidder 2 pays $4.6$ and bidder 1 pays $4.2$.
--
--   Differences from the source:
--   - encoding: bidders 1, 2; ads A1, A2, B1, B2; slots 1–3; c = (1.0, 0.7, 0.5) → bidders 0, 1; A1 = (0,0), A2 = (0,1), B1 = (1,0), B2 = (1,1); 0-based ranks; c = ![1, 7/10, 1/2]; reason: Lean convention; the same instance and the same numbers
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Example 1, pp. 7–8

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments

namespace AutobidShopping

/-- **Example 1** (GSP and VCG Payments) (Dütting, Li, Paes Leme, Spendlove and Teng,
Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Example 1, pp. 7–8).
Three slots with `c_1 = 1.0`, `c_2 = 0.7`, `c_3 = 0.5`; bidder 1 bids `b_A1 = 10`, `b_A2 = 8`;
bidder 2 bids `b_B1 = 15`, `b_B2 = 6`. The allocation is `B1, A1, A2` (then `B2`). GSP: slot 1
costs `c_1 b_A1 = 10`, slot 2 costs `c_2 b_B2 = 4.2`, slot 3 costs `c_3 b_B2 = 3`; bidder 1 pays
`7.2` and bidder 2 pays `10`. VCG: bidder 1's realized bid-welfare is `11`, bidder 2's is `15`;
without bidder 2 the optimal bid-welfare is `15.6`, without bidder 1 it is `19.2`; bidder 2 pays
`4.6` and bidder 1 pays `4.2`.

**Formalization Note.** Bidder 1 is index `0` (ads `A1 = (0,0)`, `A2 = (0,1)`), bidder 2 is
index `1` (`B1 = (1,0)`, `B2 = (1,1)`); ranks are 0-based. The bids are given directly (no
values are needed for payments). The statement says that a valid allocation exists, that every
valid allocation is `B1, A1, A2, B2`, and gives every number of the example for it:
the per-slot GSP prices `c_k τ`, both bidders' GSP payments, `W_{−i}(a, b)`, `W^opt_{−i}(b)` and
both bidders' VCG payments. -/
theorem example_1 :
    let c : Fin 3 → ℝ := ![1, 7 / 10, 1 / 2]
    let b : Item 2 2 → ℝ := fun x => ![![10, 8], ![15, 6]] x.1 x.2
    (∃ a : Alloc 2 2, IsValid b a) ∧
    ∀ a : Alloc 2 2, IsValid b a →
      (a 0 = (1, 0) ∧ a 1 = (0, 0) ∧ a 2 = (0, 1) ∧ a 3 = (1, 1)) ∧
      (ctr c 0 * gspPrice b a 0 = 10 ∧ ctr c 1 * gspPrice b a 1 = 21 / 5 ∧
        ctr c 2 * gspPrice b a 2 = 3) ∧
      gspPayment c b a 0 = 36 / 5 ∧ gspPayment c b a 1 = 10 ∧
      othersBidWelfare c b a 1 = 11 ∧ othersBidWelfare c b a 0 = 15 ∧
      optBidWelfareWithout c b 1 = 78 / 5 ∧ optBidWelfareWithout c b 0 = 96 / 5 ∧
      vcgPayment c b a 1 = 23 / 5 ∧ vcgPayment c b a 0 = 21 / 5 := by sorry

end AutobidShopping
