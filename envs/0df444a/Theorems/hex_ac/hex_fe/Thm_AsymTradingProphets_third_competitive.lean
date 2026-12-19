-- Prove2me | Theorems.hex_ac.hex_fe.Thm_AsymTradingProphets_third_competitive
-- name    : AsymTradingProphets.third_competitive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:29.167973+00:00
-- url     : https://prove2.me/theorems/acfe0cfa-55cd-5ba7-8c0f-edb287b452fb
-- title:
--   Unit capacity, nonnegative buying prices: a $1/3$-competitive online algorithm for independent requests
-- statement:
--   Consider an instance of the Asymmetric Trading Prophets problem with unit capacity $B=1$ and one initial copy $B_0=1$. There are $T$ requests, arriving in order. Request $t$ carries a price tuple $(b_t,s_t)\in(\mathbb R\cup\{+\infty\})\times\mathbb R$, drawn independently across requests from an arbitrary known distribution $D_t$. Buying a copy at request $t$ costs $b_t$ (with $b_t=+\infty$ meaning that no purchase is possible), selling a copy earns $s_t$, and within one request $b_t$ and $s_t$ may be arbitrarily correlated. Leftover copies are worth nothing. Let $\mathrm{OPT}$ be the profit of the optimal offline algorithm, which knows all tuples in advance but keeps the arrival order and the capacity.
--
--   Assume that
--
--   1. every buying price is almost surely nonnegative: $b_t\ge 0$ a.s. for every $t$ (the value $b_t=+\infty$ is allowed), and
--   2. $\mathrm{OPT}$ is integrable.
--
--   Then there is an online algorithm $\mathcal A$ (with its own independent randomness) whose profit $\mathrm{ALG}$ is integrable and satisfies
--
--   $$
--   \mathbb E[\mathrm{ALG}]\;\ge\;\frac13\,\mathbb E[\mathrm{OPT}].
--   $$
--
--   This single bound strengthens both unit-capacity results of the source in their corrected form with nonnegative buying prices: Theorem 1.2 (ratio $1/22$ for non-identical distributions) and Theorem 1.3 (ratio $1/4$ for identical distributions). It holds for arbitrary distributions, not only finitely supported ones. For comparison, Table 1 of the source lists $3$ as a lower bound on the competitive ratio for non-identical distributions with symmetric prices $b_t=s_t$ (Azar, Buchbinder, Levin and Vardi, SOSA 2026).
--
--   **Formalization Note** The statement uses the mission's model `Definitions.Def_AsymTradingProphets_Model`, exactly as in the goals `theorem_1_2_v2` and `theorem_1_3_v2`: `I.B = 1`, `I.B0 = 1`, `Integrable I.OPT I.law`, and `∀ t, ∀ᵐ p ∂ D_t, 0 ≤ p.1`. The algorithm's profit is integrable (`IntegrableFrom`) and its expectation is compared with `I.expectedOPT`.
-- source:
--   Strengthening of Theorems 1.2 (p. 4) and 1.3 (pp. 4-5) of G. Aggarwal, A. Gupta, Y. Wang, M. Zhao, Asymmetric Trading Prophets, arXiv:2607.01516v1, https://arxiv.org/abs/2607.01516, in the corrected form with nonnegative buying prices (mission goals theorem_1_2_v2, theorem_1_3_v2); model of Section 1.1 (p. 3); lower bound 3 from Table 1 (p. 4).

import Mathlib
import Definitions.hex_5b.hex_45.Def_AsymTradingProphets_Model
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

theorem third_competitive (I : Instance) (hB : I.B = 1) (hB0 : I.B0 = 1)
    (hOPT : Integrable I.OPT I.law)
    (hb : ∀ t : Fin I.T, ∀ᵐ p ∂(I.D t : Measure PriceTuple), (0 : WithTop ℝ) ≤ p.1) :
    ∃ A : OnlineAlgorithm, A.IntegrableFrom I I.B0 ∧
      (1 / 3 : ℝ) * I.expectedOPT ≤ A.expectedProfit I := by sorry

end AsymTradingProphets
