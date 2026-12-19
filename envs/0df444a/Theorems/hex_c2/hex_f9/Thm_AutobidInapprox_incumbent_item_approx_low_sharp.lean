-- Prove2me | Theorems.hex_c2.hex_f9.Thm_AutobidInapprox_incumbent_item_approx_low_sharp
-- name    : AutobidInapprox.incumbent_item_approx_low_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:30:02.37253+00:00
-- url     : https://prove2.me/theorems/c2f9a6f0-69b9-510a-9b65-81b8292ef363
-- title:
--   Lemma 3.13 second case (approximate) is tight up to $O(1/M)$
-- statement:
--   This shows that the [second case of Lemma 3.13 under approximate equilibria](p2m:theorem/8a0da52f-c3c7-52fb-b0e6-5137d7899369) is tight up to a term of order $(1+\epsilon)/M$. That lemma says that if every label autobidder of an edge satisfies $m_{e,\sigma}\le1+\epsilon$, then in every $\beta$-approximate equilibrium (Definition 2.5, Remark 2.7) the edge autobidder's share $x$ of the incumbent edge item satisfies
--
--   $$
--   x\ \ge\ \min\Big\{1,\ (1-\beta)^2(1+\epsilon)\Big(\frac1{1+\beta}-\frac1M\Big)\Big\}.
--   $$
--
--   In the paper ($\beta=0$) the edge autobidder then wins the incumbent edge item.
--
--   Let $\epsilon>0$ and $\beta\ge0$ with $\beta(1+\epsilon)\le\epsilon$, and let $M>1+\epsilon$ with $M\ge1/(1-\beta)^2$. Assume also
--
--   $$
--   (1+\epsilon)\Big(1-\frac{1+\beta}M\Big)\le\frac{1+\beta}{(1-\beta)^2}-\frac{1+\epsilon}M .
--   $$
--
--   Consider the instance with three autobidders and two items, maximum multiplier $M$, no reserve prices, and values
--
--   | | edge item | incumbent item |
--   |---|---|---|
--   | edge autobidder $E$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent autobidder | $0$ | $1$ |
--   | label autobidder $c$ | $1/M$ | $0$ |
--
--   It contains an edge gadget (Tables 4 and 5) with one label autobidder. Then there is a $\beta$-approximate autobidding equilibrium with $m_c=1+\epsilon$ in which the edge autobidder's share $x$ of the incumbent item satisfies
--
--   $$
--   x\Big(\frac{1+\beta}{(1-\beta)^2}-\frac{1+\epsilon}M\Big)=(1+\epsilon)\Big(1-\frac{1+\beta}M\Big).
--   $$
--
--   Up to the $(1+\epsilon)/M$ term in the bracket, this share equals the lower bound $(1-\beta)^2(1+\epsilon)\big(\frac1{1+\beta}-\frac1M\big)$ of the lemma. The guarantee can therefore not be improved beyond lower-order terms. In particular, for $\beta>0$ the edge autobidder need not win the whole incumbent item, unlike the exact case.
--
--   **Formalization Note** With $p=1/(1-\beta)$, the multipliers are $(Mp/(1+\epsilon),\,p^2,\,1+\epsilon)$. The edge autobidder's pacing constraint and the incumbent's RoS constraint hold with equality.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.13 (second case) and Table 5 (pp. 15-16), Table 4 (p. 14); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Near-tightness of Lemma 3.13 (second case) under approximate equilibria**
(arXiv:2602.09110v1, Lemma 3.13 and Table 5, pp. 15-16; Definition 2.5 and Remark 2.7). When every
label autobidder of an edge is low, `incumbent_item_approx_low` gives the edge autobidder a share
`x ≥ min(1, (1 − β)² (1 + ε) (1/(1 + β) − 1/M))` of the incumbent item. This lower bound is attained
up to the `(1 + ε)/M` term: for `ε > 0`, `β ≥ 0`, `β(1 + ε) ≤ ε`, `1 + ε < M`, `1/(1 − β)² ≤ M` and
`(1 + ε)(1 − (1 + β)/M) ≤ (1 + β)/(1 − β)² − (1 + ε)/M`, there is an instance with three autobidders
and two items containing an edge gadget (edge autobidder `0`, incumbent autobidder `1`, one label
autobidder `2` with `m_2 = 1 + ε`, edge item `0`, incumbent item `1`) and a `β`-approximate
autobidding equilibrium in which the edge autobidder's share `x` of the incumbent item satisfies
`x ((1 + β)/(1 − β)² − (1 + ε)/M) = (1 + ε)(1 − (1 + β)/M)`. -/
theorem incumbent_item_approx_low_sharp (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β)
    (hβ : β * (1 + ε) ≤ ε) (hM : 1 + ε < M) (hM2 : 1 / (1 - β) ^ 2 ≤ M)
    (hX : (1 + ε) * (1 - (1 + β) / M) ≤ (1 + β) / (1 - β) ^ 2 - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = 1 + ε ∧
      x 0 1 * ((1 + β) / (1 - β) ^ 2 - (1 + ε) / M) = (1 + ε) * (1 - (1 + β) / M) := by
  sorry

end AutobidInapprox
