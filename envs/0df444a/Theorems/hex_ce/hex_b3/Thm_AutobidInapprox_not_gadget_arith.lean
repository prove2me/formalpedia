-- Prove2me | Theorems.hex_ce.hex_b3.Thm_AutobidInapprox_not_gadget_arith
-- name    : AutobidInapprox.not_gadget_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:09:40.438373+00:00
-- url     : https://prove2.me/theorems/ceb36304-f5a4-5ce3-9221-dd4d062e9f67
-- title:
--   Lemma 3.9 arithmetic: items 1–2 cost $2+2\varepsilon>2+\varepsilon$
-- statement:
--   These are the computations in the proof of Lemma 3.9 (the NOT gadget, Table 3), at scaling $\eta=1$.
--
--   The output autobidder (multiplier $m_0\ge1$) competes with the input autobidder (multiplier $m\le M$) on item 1. The output autobidder values item 1 at $1+\varepsilon$ and the input autobidder values it at $1/M$. Item 2 has reserve price $1+2\varepsilon$ and value $1$ for the output autobidder. Let $\varepsilon>0$ and $M>0$. Then:
--
--   1. the output autobidder strictly outbids the input autobidder, $m\cdot\frac1M<m_0(1+\varepsilon)$, so "the item is always obtained by the output autobidder";
--   2. when $m=M$, obtaining items 1 and 2 costs
--   $$M\cdot\frac1M+(1+2\varepsilon)=2+2\varepsilon,$$
--   3. which exceeds their value $(1+\varepsilon)+1=2+\varepsilon$.
--
--   Hence, when the input is high ($m=M$), a multiplier above $1+2\varepsilon$ would also procure item 2 and violate the output autobidder's RoS constraint. So the output multiplier is at most $1+2\varepsilon$, as stated in Lemma 3.9.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Lemma 3.9 in Section A.2 (p. 28) and Table 3 (p. 14)

import Mathlib

namespace AutobidInapprox

/-- **Arithmetic in the proof of Lemma 3.9** (arXiv:2602.09110v1, Table 3 and p. 28). The output
autobidder (multiplier `m₀ ≥ 1`) values item 1 at `1 + ε` and the input autobidder (multiplier
`m ≤ M`) values it `1/M`, so the output autobidder strictly outbids the input. When `m = M`, winning
items 1 and 2 (item 2 with reserve price `1 + 2ε`, value `1`) costs `M·(1/M) + (1 + 2ε) = 2 + 2ε`,
which exceeds their value `(1 + ε) + 1 = 2 + ε`. -/
theorem not_gadget_arith (ε M m₀ m : ℝ) (hε : 0 < ε) (hM : 0 < M) (hm₀ : 1 ≤ m₀) (hm : m ≤ M) :
    m * (1 / M) < m₀ * (1 + ε) ∧ M * (1 / M) + (1 + 2 * ε) = 2 + 2 * ε ∧
    (1 + ε) + 1 < 2 + 2 * ε := by sorry

end AutobidInapprox
