-- Prove2me | Theorems.hex_c9.hex_57.Thm_IncoherentPurity_Adaptive_np_double_factory
-- name    : IncoherentPurity.Adaptive.np_double_factory
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:05:39.666032+00:00
-- url     : https://prove2.me/theorems/c9572949-5826-5a90-bee6-0753ec417618
-- title:
--   Doubling Bernoulli factory
-- statement:
--   **The doubling Bernoulli factory (Nacu–Peres, Theorem 1).**
--
--   Let $0<\varepsilon<1/8$. There is a single Bernoulli factory $F$ and a constant $C$ such that, for every $p\in[0,\tfrac12-4\varepsilon]$, the following holds when $F$ is fed independent $p$-coins:
--
--   1. $F$ terminates almost surely;
--   2. $F$ outputs $1$ with probability exactly $2p$;
--   3. the expected number of input coin flips is at most $C$.
--
--   The factory may use auxiliary randomness. The doubling factory is the basic building block of Nacu and Peres's theory of fast simulation: together with closure under products and compositions, it yields factories for all real-analytic functions.
--
--   **Formalization Note.** Nacu and Peres prove exponential tails for the number of flips, uniformly in $p$; the statement here records the weaker consequence of a uniformly bounded expected number of flips.
-- source:
--   Nacu, Peres, Fast simulation of new coins from old, Ann. Appl. Probab. 15(1A) 2005, arXiv:math/0309222, Theorem 1 (p.2, proved p.11)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Nacu–Peres 2005 ("Fast simulation of new coins from old", Ann. Appl. Probab. 15(1A)),
**Theorem 1** (stated p. 2, restated and proved p. 11 via Proposition 3, Lemmas 4, 6, 8, 9 and
Proposition 7): for `0 < ε < 1/8` the function `p ↦ 2p` can be simulated for all
`p ∈ [0, 1/2 - 4ε]`, with tails `P_p(N > n) ≤ C ρⁿ` uniform in `p`.
Here: the bounded-expected-cost consequence, with auxiliary randomness allowed.

Natural language: there is a single Bernoulli factory which, fed with i.i.d. `p`-coins,
outputs a `2p`-coin for every `p ∈ [0, 1/2 - 4ε]`, using a uniformly bounded expected
number of input flips. -/
theorem np_double_factory (ε : ℝ) (hε : 0 < ε) (hε8 : ε < 1/8) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ Set.Icc 0 (1/2 - 4*ε),
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (2 * p) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  sorry

end IncoherentPurity.Adaptive
