-- Prove2me | Theorems.hex_81.hex_36.Thm_IncoherentPurity_Adaptive_np_factory_power_series
-- name    : IncoherentPurity.Adaptive.np_factory_power_series
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:05:49.368836+00:00
-- url     : https://prove2.me/theorems/8136def3-1878-4665-b72f-14a5718d6dd3
-- title:
--   Bernoulli factories for power series with nonnegative coefficients
-- statement:
--   **Power series with nonnegative coefficients (Nacu–Peres, Proposition 16).**
--
--   Let
--   $$f(p)=\sum_{n\ge0}a_np^n,\qquad a_n\ge0 .$$
--   Let $t\in(0,1]$ be such that the series converges at $t$ and $f(t)<1$. Then for every $\varepsilon>0$ there is a Bernoulli factory that simulates $f$ on $[0,t-2\varepsilon]$ with uniformly bounded expected cost.
--
--   The factory, as in Nacu–Peres, works as follows:
--
--   - draw a geometric random variable $N$;
--   - multiply $N$ independent $\frac p{t-\varepsilon}$-coins (Proposition 15) and one constant $a_Nt^N$-coin;
--   - rescale the result.
-- source:
--   Nacu, Peres, Fast simulation of new coins from old, Ann. Appl. Probab. 15(1A) 2005, arXiv:math/0309222, Proposition 16 (p.15)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Nacu–Peres 2005, **Proposition 16** (p. 15): let `f(p) = ∑ aₙ pⁿ` with all `aₙ ≥ 0`, and
`t ∈ (0,1]` with `f(t) < 1`. Then `f` can be simulated on `[0, t - 2ε]` for every `ε > 0`
(NP: draw a geometric `N`, multiply `N` coins `p/(t-ε)` (Proposition 15) and one constant
`a_N t^N`-coin). Bounded-expected-cost version. -/
theorem np_factory_power_series (a : ℕ → ℝ) (t ε : ℝ) (ha : ∀ n, 0 ≤ a n) (ht0 : 0 < t)
    (ht1 : t ≤ 1) (hε : 0 < ε) (hsum : Summable (fun n => a n * t ^ n))
    (hlt : ∑' n, a n * t ^ n < 1) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ Set.Icc 0 (t - 2*ε),
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (∑' n, a n * p ^ n) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  sorry

end IncoherentPurity.Adaptive
