-- Prove2me | Theorems.hex_ce.hex_68.Thm_AutobidInapprox_seq_poa_two_minus_inv_cap_tight
-- name    : AutobidInapprox.seq_poa_two_minus_inv_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:41:29.193252+00:00
-- url     : https://prove2.me/theorems/ce6854cb-a3ce-569f-be4f-54d8c51de9d3
-- title:
--   Second-price sequences: the bound $2-1/M$ is attained
-- statement:
--   For every multiplier cap $M\ge1$ and every number of rounds $T\ge1$ there is a plain instance with two autobidders, two items and multiplier cap $M$, together with a sequence $\big(m^{(t)},x^{(t)}\big)_{t=1}^T$ of second-price auctions satisfying Items 1–4 of Definition 4.1 with exact ($\beta=0$) time-average RoS constraints, such that
--
--   $$
--   \overline{\mathrm{Wel}}=\frac1T\sum_{t=1}^T\mathrm{Wel}\big(x^{(t)}\big)=1,
--   \qquad
--   \sup_{x^*}\mathrm{Wel}(x^*)=2-\frac1M .
--   $$
--
--   Hence the guarantee $M\cdot\mathrm{OPT}\le(2M-1)\,\overline{\mathrm{Wel}}$ for exact second-price sequences under cap $M$ holds with equality on this instance. Allowing time-varying multipliers therefore does not push the worst case below $2-1/M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) and sequence welfare (p. 19)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The sequence bound `2 − 1/M` is tight** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19). For
every cap `M ≥ 1` and every number of rounds `T ≥ 1` there is a plain instance with two autobidders
and two items and multiplier cap `M`, with a second-price sequence satisfying the exact (`β = 0`)
time-average RoS constraints whose average welfare is `1`, while the optimal welfare is `2 − 1/M`. -/
theorem seq_poa_two_minus_inv_cap_tight (M : ℝ) (hM : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧ I.seqWelfare T x = 1 ∧
      I.optAllocWelfare = 2 - 1 / M := by
  sorry

end AutobidInapprox
