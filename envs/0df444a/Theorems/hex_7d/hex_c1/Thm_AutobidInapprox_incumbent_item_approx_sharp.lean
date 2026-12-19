-- Prove2me | Theorems.hex_7d.hex_c1.Thm_AutobidInapprox_incumbent_item_approx_sharp
-- name    : AutobidInapprox.incumbent_item_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:02.993845+00:00
-- url     : https://prove2.me/theorems/7dc1b42f-d8aa-54bf-ba6d-53f839636482
-- title:
--   Lemma 3.13 (approximate) is tight: $(1-\beta-\frac{1+\epsilon}{M})x=\epsilon+\beta$ is attained
-- statement:
--   This shows that the [first case of Lemma 3.13 under approximate equilibria](p2m:theorem/2ca86ff0-4d47-5b46-acc5-534e9a31c804) is tight. That lemma says that if some label autobidder of an edge has $m_{e,\sigma}=M$, then in every $\beta$-approximate equilibrium (Definition 2.5, Remark 2.7) the edge autobidder's share $x$ of the incumbent edge item satisfies
--
--   $$
--   \Big(1-\beta-\frac{1+\epsilon}{M}\Big)\,x\ \le\ \epsilon+\beta .
--   $$
--
--   In the paper ($\beta=0$) this is the statement that the incumbent edge autobidder wins at least a $1-2\epsilon$ fraction of the incumbent item.
--
--   Let $\epsilon>0$, $\beta\ge0$, $M\ge1+\epsilon$ and $\epsilon+\beta\le1-\beta-(1+\epsilon)/M$. Consider the instance with three autobidders and two items, maximum multiplier $M$, no reserve prices, and values
--
--   | | edge item | incumbent item |
--   |---|---|---|
--   | edge autobidder $E$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent autobidder | $0$ | $1$ |
--   | label autobidder $c$ | $1/M$ | $0$ |
--
--   It contains an edge gadget (Tables 4 and 5) with one label autobidder. Then there is a $\beta$-approximate autobidding equilibrium with $m_c=M$ in which
--
--   $$
--   \Big(1-\beta-\frac{1+\epsilon}{M}\Big)\,x_{E,\iota}\ =\ \epsilon+\beta .
--   $$
--
--   So the share of the incumbent item lost to the edge autobidder can be as large as $(\epsilon+\beta)/(1-\beta-(1+\epsilon)/M)$. The welfare bounds built on Lemma 3.13 (bound (9) and its approximate versions) are therefore tight in this term.
--
--   **Formalization Note** The multipliers are $(M/(1+\epsilon),1,M)$. The edge autobidder wins the edge item and the share $x$ of the incumbent item, and its RoS constraint holds with equality.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.13 and Table 5 (pp. 15-16), Table 4 (p. 14); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Tightness of Lemma 3.13 (first case) under approximate equilibria** (arXiv:2602.09110v1,
Lemma 3.13 and Table 5, pp. 15-16; Definition 2.5 and Remark 2.7). The bound
`(1 − β − (1 + ε)/M) x_{E,ι} ≤ ε + β` of `incumbent_item_approx` (when some `m_{e,σ} = M`) is attained:
for `ε > 0`, `β ≥ 0`, `M ≥ 1 + ε` and `ε + β ≤ 1 − β − (1 + ε)/M` there is an instance with three
autobidders and two items containing an edge gadget (edge autobidder `0`, incumbent autobidder `1`,
one label autobidder `2` with `m_2 = M`, edge item `0`, incumbent item `1`) and a `β`-approximate
autobidding equilibrium in which the edge autobidder's share `x` of the incumbent item satisfies
`(1 − β − (1 + ε)/M) x = ε + β`. -/
theorem incumbent_item_approx_sharp (ε β M : ℝ) (hε : 0 < ε) (hβ0 : 0 ≤ β) (hM : 1 + ε ≤ M)
    (hD : ε + β ≤ 1 - β - (1 + ε) / M) :
    ∃ (I : Instance (Fin 3) (Fin 2)) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 2 → ℝ),
      I.M = M ∧ EdgeGadget I ε 0 1 (fun _ : Unit => (2 : Fin 3)) 0 1 ∧
      I.IsApproxEquilibrium β m x ∧ m 2 = M ∧
      (1 - β - (1 + ε) / M) * x 0 1 = ε + β := by
  sorry

end AutobidInapprox
