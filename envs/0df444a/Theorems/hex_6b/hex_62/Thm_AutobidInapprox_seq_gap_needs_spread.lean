-- Prove2me | Theorems.hex_6b.hex_62.Thm_AutobidInapprox_seq_gap_needs_spread
-- name    : AutobidInapprox.seq_gap_needs_spread
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:03:41.413552+00:00
-- url     : https://prove2.me/theorems/6b62fbfd-8eaf-5caf-8c45-6f65cadbe029
-- title:
--   Sequences with welfare gap $2-\varepsilon$ need a round with multiplier ratio above $1/\varepsilon$
-- statement:
--   Let $I$ be an instance with nonnegative values and at least one autobidder. Let $(m^{(t)},x^{(t)})_{t=1}^T$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1), with average welfare $\overline{\mathrm{Wel}}$. Let $\varepsilon>0$ and suppose
--
--   $$
--   (2-\varepsilon)\,\overline{\mathrm{Wel}}+(1-\varepsilon)\,|N|\,\beta\;<\;\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   Then in some round $t\in\{1,\dots,T\}$ there are autobidders $i,i'$ with
--
--   $$
--   m^{(t)}_{i'}\;<\;\varepsilon\,m^{(t)}_i .
--   $$
--
--   Theorem 4.5 shows that computing a sequence that approximates the optimal one within $2-\varepsilon$ is NP-hard. This statement shows that sequences which are this far from optimal must, in at least one round, use multipliers whose ratio exceeds $1/\varepsilon$. Sequences whose multipliers stay within a factor $1/\varepsilon$ of each other in every round are automatically $(2-\varepsilon)$-approximations, up to the additive slack $(1-\varepsilon)|N|\beta$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), Theorem 4.5 (p. 20), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Learning sequences with a welfare gap `2 − ε` need widely spread multipliers in some round**
(Definition 4.1, arXiv:2602.09110v1, pp. 18-19, with the accounting of Proposition 2.6, p. 9 and
Section A.1, p. 26, in view of Theorem 4.5, p. 20). Let `T ≥ 1` rounds of second-price auctions
satisfy the `β`-approximate time-average RoS constraints on an instance with nonnegative values and at
least one autobidder, and let `ε > 0`. If
`(2 − ε) · SeqWel + (1 − ε) · |N| · β < sup_{x*} Wel(x*)`, then in some round `t` there are
autobidders `i, i'` with `m^{(t)}_{i'} < ε · m^{(t)}_i`. -/
theorem seq_gap_needs_spread {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (ε : ℝ)
    (hε : 0 < ε)
    (hgap : (2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β <
      I.optAllocWelfare) :
    ∃ t ∈ Finset.Icc 1 T, ∃ i i', m t i' < ε * m t i := by
  sorry

end AutobidInapprox
