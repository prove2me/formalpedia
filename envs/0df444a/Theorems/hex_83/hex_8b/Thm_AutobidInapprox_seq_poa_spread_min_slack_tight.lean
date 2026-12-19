-- Prove2me | Theorems.hex_83.hex_8b.Thm_AutobidInapprox_seq_poa_spread_min_slack_tight
-- name    : AutobidInapprox.seq_poa_spread_min_slack_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T14:37:43.85595+00:00
-- url     : https://prove2.me/theorems/838b9d93-13d1-522e-b8cd-fcaf46c2a287
-- title:
--   Tightness of $\kappa\,OPT\le(2\kappa-1)SeqWel+(\kappa-1)\sum_i\min(\beta,(M-1)W_i)$
-- statement:
--   This theorem shows that the spread and value-ratio forms of the per-bidder capped-slack price-of-anarchy bound for second-price sequences cannot be improved.
--
--   Fix $1\le\kappa\le M$, a slack $0\le\beta\le1-\frac1\kappa$ and a horizon $T\ge1$. There exist a valid instance $I$ with two autobidders, two items, cap $M$ and no reserve prices, together with a $\beta$-approximate second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$ (Definition 4.1), such that:
--
--   1. in every round, $m^{(t)}_i\le\kappa\,m^{(t)}_{i'}$ for all bidders $i,i'$;
--   2. $v_{i'j}\le\kappa\,v_{ij}$ whenever $v_{ij}>0$;
--   3. $\mathrm{SeqWel}=1-\beta$ and $\mathrm{OPT}=2-\beta-\frac1\kappa$;
--   4. equality holds:
--   $$\kappa\cdot\mathrm{OPT}=(2\kappa-1)\,\mathrm{SeqWel}+(\kappa-1)\sum_i\min\bigl(\beta,(M-1)W_i\bigr),$$
--   where $W_i$ is the time-average welfare of autobidder $i$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Tightness of the spread and value-ratio capped-slack sequence price-of-anarchy bounds**
(Definition 4.1, pp. 18-19, of arXiv:2602.09110v1, with Proposition 2.6, p. 9). For every
`1 ≤ κ ≤ M`, slack `0 ≤ β ≤ 1 - 1/κ` and horizon `T ≥ 1` there is a valid two-bidder, two-item
instance with cap `M` and no reserves, together with a `β`-approximate second-price sequence whose
multipliers have spread at most `κ` and whose values have ratio at most `κ`, for which
`κ · OPT = (2κ - 1) SeqWel + (κ - 1) Σ_i min(β, (M - 1) W_i)`. So
`seq_poa_spread_min_slack` and `seq_poa_value_ratio_min_slack` cannot be improved. -/
theorem seq_poa_spread_min_slack_tight (M κ β : ℝ) (hκ : 1 ≤ κ) (hκM : κ ≤ M) (hβ0 : 0 ≤ β) (hβM : β ≤ 1 - 1 / κ)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T β m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ κ * I.val i j) ∧
      I.seqWelfare T x = 1 - β ∧ I.optAllocWelfare = 2 - β - 1 / κ ∧
      κ * I.optAllocWelfare =
        (2 * κ - 1) * I.seqWelfare T x + (κ - 1) *
          ∑ i, min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) := by
  sorry

end AutobidInapprox
