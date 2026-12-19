-- Prove2me | Theorems.hex_d2.hex_c2.Thm_AutobidInapprox_nand_gadget_arith
-- name    : AutobidInapprox.nand_gadget_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:07:37.915893+00:00
-- url     : https://prove2.me/theorems/d2c28c56-553e-54f0-ae07-0e4efdfefe8c
-- title:
--   Lemma 3.8 arithmetic: output wins items 1–2; items 1–3 cost $2+3\varepsilon>2+2\varepsilon$
-- statement:
--   These are the computations in the proof of Lemma 3.8 (the NAND gadget, Table 2), at scaling $\eta=1$.
--
--   The output autobidder, with multiplier $m_0\ge1$, competes with the first input autobidder (multiplier $m\le M$) on item 1 and with the second input autobidder (multiplier $m'\le M$) on item 2. On each of these items the output autobidder has value $\tfrac12+\varepsilon$ and the input autobidder has value $\tfrac1{2M}$. Item 3 has reserve price $1+3\varepsilon$ and value $1$ for the output autobidder. Let $\varepsilon>0$ and $M>0$. Then:
--
--   1. the output autobidder strictly outbids both input autobidders on their items:
--   $$m\cdot\frac1{2M}<m_0\Bigl(\frac12+\varepsilon\Bigr),\qquad m'\cdot\frac1{2M}<m_0\Bigl(\frac12+\varepsilon\Bigr);$$
--   2. when $m=m'=M$, obtaining items 1–3 costs
--   $$\frac M{2M}+\frac M{2M}+(1+3\varepsilon)=2+3\varepsilon,$$
--   3. which exceeds their total value $(\tfrac12+\varepsilon)+(\tfrac12+\varepsilon)+1=2+2\varepsilon$.
--
--   Items 2 and 3 show that the output multiplier cannot exceed $1+3\varepsilon$ when both inputs are high, since otherwise its RoS constraint would be violated. Item 1 shows that it is the output autobidder that always wins items 1 and 2. The paper's sentence "this guarantees that the input autobidder always obtains both items" should read "output autobidder".
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Lemma 3.8 in Section A.2 (pp. 27-28) and Table 2 (p. 13)

import Mathlib

namespace AutobidInapprox

/-- **Arithmetic in the proof of Lemma 3.8** (arXiv:2602.09110v1, Table 2 and p. 27). The output
autobidder (multiplier `m₀ ≥ 1`) values items 1 and 2 at `1/2 + ε`, the input autobidders
(multipliers `m, m' ≤ M`) value them `1/(2M)`; so the output autobidder strictly outbids both inputs.
When `m = m' = M`, winning items 1–3 (item 3 with reserve price `1 + 3ε`, value `1`) costs
`M/(2M) + M/(2M) + (1 + 3ε) = 2 + 3ε`, which exceeds their value `2 + 2ε`. -/
theorem nand_gadget_arith (ε M m₀ m m' : ℝ) (hε : 0 < ε) (hM : 0 < M) (hm₀ : 1 ≤ m₀)
    (hm : m ≤ M) (hm' : m' ≤ M) :
    m * (1 / (2 * M)) < m₀ * (1 / 2 + ε) ∧ m' * (1 / (2 * M)) < m₀ * (1 / 2 + ε) ∧
    M * (1 / (2 * M)) + M * (1 / (2 * M)) + (1 + 3 * ε) = 2 + 3 * ε ∧
    (1 / 2 + ε) + (1 / 2 + ε) + 1 < 2 + 3 * ε := by sorry

end AutobidInapprox
