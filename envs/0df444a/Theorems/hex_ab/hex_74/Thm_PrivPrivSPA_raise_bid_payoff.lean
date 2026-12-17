-- Prove2me | Theorems.hex_ab.hex_74.Thm_PrivPrivSPA_raise_bid_payoff
-- name    : PrivPrivSPA.raise_bid_payoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:09:36.771487+00:00
-- url     : https://prove2.me/theorems/ab74ff0c-23fe-5747-a124-d14cc2941776
-- title:
--   A lower bound for the gain from raising a bid
-- statement:
--   Consider raising bidder $i$’s bid to a floor $t\ge0$ while leaving all rival bids fixed. The bid may also remain unchanged if the value $v$ is below $t$. With $\omega_i$ the original allocation probability, the gain in realized payoff satisfies
--   $$u_i'-u_i\ge \mathbf 1_{\max b<t}(1-\omega_i)v-t.$$
--   All original bids and the bidder value are nonnegative.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix F, necessity in Proposition 4.2, pp. 40–43; the threshold-deviation payoff estimate including ties and capped admissible deviations.

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA
variable {N : ℕ}

theorem PrivPrivSPA.raise_bid_payoff {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (b : Fin N → ℝ) (v t : ℝ)
    (ht : 0 ≤ t) (hv : 0 ≤ v) (hb : ∀ j, 0 ≤ b j)
    (d : Fin N → ℝ) (hother : ∀ j ≠ i, d j = b j)
    (hraise : d i = b i ∨ d i = max t (b i)) (hcover : t ≤ v → d i = max t (b i)) :
    (if maxv b < t then (1-alloc b i)*v else 0) - t ≤
      alloc d i * (v-secmax d) - alloc b i * (v-secmax b) := by sorry
