-- Prove2me | Theorems.hex_cb.hex_c2.Thm_AutobidInapprox_seq_poa_additive_needed
-- name    : AutobidInapprox.seq_poa_additive_needed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:53:21.452005+00:00
-- url     : https://prove2.me/theorems/cbc2da75-6391-5916-bef7-94e8c73d66d9
-- title:
--   Sequence PoA needs its additive slack: $\mathrm{Wel}=\beta/M$, $\mathrm{OPT}=\beta$
-- statement:
--   This theorem shows that the additive slack in the price-of-anarchy bound for second-price sequences (Definition 4.1) cannot be dropped.
--
--   Fix $\beta > 0$, a multiplier cap $M \ge 1$ and a horizon $T \ge 1$. Then there exist
--
--   1. a plain instance (no reserve prices, no signals) with two autobidders, one item, nonnegative values and multiplier cap $M$, and
--   2. a second-price sequence $(\boldsymbol m^{(t)}, \boldsymbol x^{(t)})_{t=1}^T$ satisfying the $\beta$-approximate time-average RoS constraints of Definition 4.1,
--
--   such that
--   $$
--   \frac1T\sum_{t=1}^T \sum_{i}\sum_j x^{(t)}_{ij} v_{ij} \;=\; \frac{\beta}{M}
--   \qquad\text{while}\qquad
--   \sup_{x^*} \mathrm{LWel}(x^*) \;=\; \beta .
--   $$
--
--   So for $\beta>0$ the ratio between the optimal welfare and the welfare of a $\beta$-approximate second-price sequence can be as large as the multiplier cap $M$, which is unbounded. Exact RoS constraints give a price of anarchy of at most $2$ (Proposition 2.6), and the round-by-round analogue for sequences reads $\mathrm{OPT} \le 2\,\mathrm{Wel} + |N|\beta$. This example shows that the additive term $|N|\beta$ there is genuinely needed and cannot be replaced by a multiplicative loss.
--
--   **Formalization Note** The instance is `Instance (Fin 2) (Fin 1)` with zero reserves and signals and `I.M = M`; the welfare of the sequence is `seqWelfare` and the optimum is `optAllocWelfare`, the supremum of the welfare over all fractional allocations.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 10; proof in Section A.1)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The additive slack in the sequence price-of-anarchy bound is necessary** (arXiv:2602.09110v1,
Definition 4.1, pp. 18-19, and Proposition 2.6). For every `β > 0`, every `M ≥ 1` and every horizon
`T ≥ 1` there is a plain instance with two autobidders, one item and multiplier cap `M`, and a
second-price sequence satisfying the `β`-approximate time-average RoS constraints, whose average
welfare is `β / M` while the optimal welfare is `β`. Hence for `β > 0` the ratio of optimal to
sequence welfare can be as large as `M`, so the bound `OPT ≤ 2 · Wel + |N| β` cannot drop its
additive term. -/
theorem seq_poa_additive_needed (β M : ℝ) (hβ : 0 < β) (hM : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 1)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 1 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.M = M ∧ I.IsSecondPriceSeq T β m x ∧
      I.seqWelfare T x = β / M ∧ I.optAllocWelfare = β := by
  sorry

end AutobidInapprox
