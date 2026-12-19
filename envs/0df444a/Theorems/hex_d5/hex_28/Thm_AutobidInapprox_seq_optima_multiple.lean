-- Prove2me | Theorems.hex_d5.hex_28.Thm_AutobidInapprox_seq_optima_multiple
-- name    : AutobidInapprox.seq_optima_multiple
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:50:08.874689+00:00
-- url     : https://prove2.me/theorems/d5286a5b-1fd1-5764-aff8-015dae692e0c
-- title:
--   Best and worst sequence objectives are monotone along multiples of the horizon
-- statement:
--   Let $I$ be an instance of parallel second-price auctions without reserve prices, with at least one autobidder, nonnegative values and multiplier cap $M\ge1$, and fix a slack $\beta\ge0$. For a horizon $T\ge1$ let $\mathcal R_T$ and $\mathcal W_T$ be the sets of average revenues and average welfares of second-price sequences of length $T$ satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then for all integers $T\ge1$ and $k\ge1$,
--
--   $$
--   \sup\mathcal R_T\le\sup\mathcal R_{kT},\qquad \inf\mathcal R_{kT}\le\inf\mathcal R_T,
--   $$
--
--   $$
--   \sup\mathcal W_T\le\sup\mathcal W_{kT},\qquad \inf\mathcal W_{kT}\le\inf\mathcal W_T .
--   $$
--
--   In words: lengthening the horizon by an integer factor can only widen the range of attainable average revenue and welfare. This monotonicity along multiples is a basic property of the revenue benchmark of Theorem 4.5 and of the welfare objective of Section 4, and complements the existence of their limits as $T\to\infty$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 and the revenue/welfare objectives of Section 4 (pp. 18-20)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Optimal sequence values improve along multiples of the horizon** (Definition 4.1 and the
objectives of Section 4, arXiv:2602.09110v1, pp. 18-20). On an instance without reserve prices, with
at least one autobidder, nonnegative values and cap `M ≥ 1`, let `T ≥ 1`, `k ≥ 1` and `β ≥ 0`. The
best average revenue and welfare of second-price sequences satisfying the `β`-approximate time-average
RoS constraints over horizon `kT` are at least those over horizon `T`, and the worst ones are at most
those over horizon `T`. -/
theorem seq_optima_multiple {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T k : ℕ) (hT : 1 ≤ T) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β) :
    let R := fun T : ℕ => {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
    let W := fun T : ℕ => {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x}
    sSup (R T) ≤ sSup (R (k * T)) ∧ sInf (R (k * T)) ≤ sInf (R T) ∧
      sSup (W T) ≤ sSup (W (k * T)) ∧ sInf (W (k * T)) ≤ sInf (W T) := by
  sorry

end AutobidInapprox
