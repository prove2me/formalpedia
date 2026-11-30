-- Prove2me | Theorems.hex_9f.hex_b6.Thm_TwoOptAllExp_TSP_length_P
-- name    : TwoOptAllExp.TSP.length_P
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:59:23.15613+00:00
-- url     : https://prove2.me/theorems/9fb68354-c9f2-515a-b43c-8c07572b57a3
-- title:
--   $|P_1| = 3$ and $|P_n| = 9\cdot 2^{n-1}-7$ for $n \ge 2$
-- statement:
--   The length of the canonical sequence $P_n$ (proof of Corollary 14, p. 24).
--
--   For $n\ge1$, the forward traversal $P_n$ defined by the recursions (3)–(6) has
--   $$
--   |P_n| = \begin{cases} 3 & \text{if } n = 1,\\ 9\cdot 2^{n-1}-7 & \text{if } n\ge 2.\end{cases}
--   $$
--   Indeed $|P_k|=|Q_k|$ for all $k$, $|P_1|=3$, $|P_2|=11$, and $|P_k|=2|P_{k-1}|+7$ for $k\ge3$.
-- source:
--   Heimann, Hoang, Hougardy, Closing All-Exp Gaps in Local Search for the TSP and Maximum Constraint Assignment (STOC 2027 #112), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/112.pdf, §4.4, proof of Corollary 14, p. 24

import Mathlib
import Definitions.hex_0d.hex_ec.Def_TwoOptAllExp_TSP_AbsDyn

namespace TwoOptAllExp.TSP

/-- The length of `P_n`. -/
theorem length_P (n : ℕ) (hn : 1 ≤ n) :
    (n = 1 → (P n).length = 3) ∧ (2 ≤ n → (P n).length = 9 * 2 ^ (n - 1) - 7) := by sorry

end TwoOptAllExp.TSP
