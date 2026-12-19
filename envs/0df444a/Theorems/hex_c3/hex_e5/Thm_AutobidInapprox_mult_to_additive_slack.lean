-- Prove2me | Theorems.hex_c3.hex_e5.Thm_AutobidInapprox_mult_to_additive_slack
-- name    : AutobidInapprox.mult_to_additive_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:30:45.09965+00:00
-- url     : https://prove2.me/theorems/c3e51a55-ef1f-5ab6-a329-408023db7077
-- title:
--   Multiplicative RoS slack $\beta$ gives additive slack $\beta B$ (footnote 10)
-- statement:
--   This relates the two notions of approximate RoS constraint used in the paper. Footnote 10 notes: "Compared to Definition 2.5, here we consider an additive approximation, since this is more in line with guarantees obtained under learning dynamics."
--
--   Let $(\boldsymbol m,\boldsymbol x)$ satisfy the following:
--
--   1. multipliers $m_i\in[1,M]$ and allocations $x_{ij}\in[0,1]$;
--   2. only top bidders win, and every item is fully allocated;
--   3. the multiplicative RoS constraint of Definition 2.5, $(1-\beta)P_i\le V_i$ for every autobidder $i$.
--
--   Here $V_i=\sum_jx_{ij}v_{ij}$ is the value and $P_i=\sum_jx_{ij}p_{ij}$ the second-price payment of $i$. Suppose $\beta\ge0$ and every payment satisfies $P_i\le B$. Then for every $T\ge1$, repeating $(\boldsymbol m,\boldsymbol x)$ in each of $T$ rounds yields a second-price sequence satisfying the $\beta B$-approximate time-average RoS constraints of Definition 4.1:
--   $$\frac1T\sum_{t=1}^T V_i\ \ge\ \frac1T\sum_{t=1}^T P_i-\beta B .$$
--
--   Thus a multiplicative slack $\beta$ converts into an additive slack $\beta B$, where $B$ is the payment scale. Because instances can be rescaled (Claim 2.3), the additive notion is the more stringent one for a fixed $\beta$ on large-value instances.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, footnote 10 (p. 19), Definition 2.5 Item 4 (p. 9) and Definition 4.1 Item 4 (pp. 18-19)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

namespace AutobidInapprox

/-- **Multiplicative versus additive RoS slack** (arXiv:2602.09110v1, footnote 10, p. 19:
"Compared to Definition 2.5, here we consider an additive approximation"). Suppose `(m, x)` has
multipliers in `[1, M]`, allocations in `[0, 1]`, only top bidders winning, full allocation, and the
multiplicative RoS constraints `(1 − β) P_i ≤ V_i` of Definition 2.5 (with `P_i` the second-price
payment and `V_i` the value of autobidder `i`), where `β ≥ 0` and every payment is at most `B`.
Then repeating `(m, x)` for `T ≥ 1` rounds is a second-price sequence satisfying the
`βB`-approximate (additive) time-average RoS constraints of Definition 4.1. -/
theorem mult_to_additive_slack {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : N → ℝ) (x : N → S → ℝ) (β B : ℝ) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M) (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    (htop : ∀ i j, 0 < x i j → I.IsTopBid m i j) (hfull : ∀ j, ∑ i, x i j = 1)
    (hros : ∀ i, (1 - β) * ∑ j, x i j * I.highestOther m i j ≤ ∑ j, x i j * I.val i j)
    (hB : ∀ i, ∑ j, x i j * I.highestOther m i j ≤ B) :
    I.IsSecondPriceSeq T (β * B) (fun _ => m) (fun _ => x) := by sorry

end AutobidInapprox
