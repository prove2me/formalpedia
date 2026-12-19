-- Prove2me | Theorems.hex_cf.hex_61.Thm_AutobidInapprox_seq_poa_multiplier_spread_tight
-- name    : AutobidInapprox.seq_poa_multiplier_spread_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:49:05.996661+00:00
-- url     : https://prove2.me/theorems/cf61c2f3-8ab3-579f-a676-f2f70562784d
-- title:
--   The sequence spread bound $2-1/\kappa$ is tight
-- statement:
--   For all real numbers $1\le\kappa\le M$ and every number of rounds $T\ge1$, there is an instance with two autobidders, two items, nonnegative values, no reserve prices, and multiplier cap $M$, with the following property. It admits a second-price sequence $(m^{(t)},x^{(t)})_{t=1}^T$ satisfying the exact ($\beta=0$) time-average RoS constraints of Definition 4.1 such that:
--
--   1. in every round the multipliers have spread at most $\kappa$: $m^{(t)}_i\le\kappa\,m^{(t)}_{i'}$ for all $i,i'$;
--   2. the average welfare is $\overline{\mathrm{Wel}}=1$;
--   3. the optimal welfare is
--   $$
--   \sup_{x^*}\mathrm{Wel}(x^*)=2-\frac1\kappa .
--   $$
--
--   Every such sequence satisfies $\kappa\,\mathrm{OPT}\le(2\kappa-1)\overline{\mathrm{Wel}}+(\kappa-1)|N|\beta$. This example shows that bound is attained when $\beta=0$, for every spread $\kappa$, cap $M\ge\kappa$ and horizon $T$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), Proposition 2.6 (p. 9), and the remark in the proof of Theorem 4.5 (p. 33) that an equilibrium satisfies Definition 4.1

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The sequence spread bound `2 − 1/κ` is tight** (Definition 4.1, arXiv:2602.09110v1,
pp. 18-19, with the accounting of Proposition 2.6, p. 9). For all `1 ≤ κ ≤ M` and every number of
rounds `T ≥ 1` there is a plain instance with two autobidders, two items and multiplier cap `M`, with
a second-price sequence satisfying the exact (`β = 0`) time-average RoS constraints whose
multipliers have spread at most `κ` in every round, whose average welfare is `1`, while the optimal
welfare is `2 − 1/κ`. -/
theorem seq_poa_multiplier_spread_tight (M κ : ℝ) (hκ1 : 1 ≤ κ) (hκM : κ ≤ M) (T : ℕ)
    (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') ∧ I.seqWelfare T x = 1 ∧
      I.optAllocWelfare = 2 - 1 / κ := by
  sorry

end AutobidInapprox
