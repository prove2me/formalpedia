-- Prove2me | Theorems.hex_9e.hex_84.Thm_AutobidInapprox_seq_poa_two_strict
-- name    : AutobidInapprox.seq_poa_two_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:47:42.697301+00:00
-- url     : https://prove2.me/theorems/9e8446d2-5f24-50b1-bc77-302e6668059a
-- title:
--   Strict sequence price of anarchy: $\mathrm{OPT}<2\,\overline{\mathrm{Wel}}$ for exact time-average RoS
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values $v_{ij}\ge0$. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the exact time-average RoS constraints, that is, Definition 4.1 with $\beta=0$. If the optimal welfare $\mathrm{OPT}=\sup_{x^*}\mathrm{Wel}(x^*)$ is positive, then
--
--   $$
--   \mathrm{OPT}<2\cdot\frac1T\sum_{t=1}^T\mathrm{Wel}\bigl(x^{(t)}\bigr).
--   $$
--
--   The argument of Proposition 2.6, applied round by round, gives $\mathrm{OPT}\le2\,\mathrm{Wel}+|N|\beta$ for $\beta$-approximate sequences. For $\beta>0$ the additive term cannot be dropped. This theorem shows that for $\beta=0$ the bound $2$ is never attained. Together with the sequences of average welfare $1+\varepsilon$ against $\mathrm{OPT}=2$, the sequence price of anarchy $2$ is a supremum but not a maximum.
--
--   The proof refines the per-round accounting. Fix for each item a bidder $i^*_j$ of highest value, and let $B$ be the total welfare collected over all rounds by winners other than $i^*_j$. Then $T\cdot\mathrm{OPT}\le2\sum_t\mathrm{Wel}(x^{(t)})-B$. If $B=0$, every such winner has value $0$ and is a top bidder, so all competing bids, and hence the payments of those winners, vanish. In that case $\mathrm{OPT}$ is at most the average welfare.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Proposition 2.6 (p. 9) with its proof in Section A.1 (p. 26), applied to Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The sequence price-of-anarchy bound 2 is never attained for exact RoS** (strict form of the
bound `OPT ≤ 2 · Wel + |N| β` for `β = 0`: the argument of Proposition 2.6, arXiv:2602.09110v1,
Section A.1, p. 26, applied round by round to Definition 4.1, pp. 18-19). For a second-price
sequence satisfying the exact (`β = 0`) time-average RoS constraints on an instance with nonnegative
values and at least one autobidder, if the optimal welfare is positive then it is strictly less
than twice the average welfare of the sequence. -/
theorem seq_poa_two_strict {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T 0 m x)
    (hpos : 0 < I.optAllocWelfare) :
    I.optAllocWelfare < 2 * I.seqWelfare T x := by
  sorry

end AutobidInapprox
