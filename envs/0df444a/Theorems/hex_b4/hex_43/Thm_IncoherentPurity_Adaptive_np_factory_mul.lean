-- Prove2me | Theorems.hex_b4.hex_43.Thm_IncoherentPurity_Adaptive_np_factory_mul
-- name    : IncoherentPurity.Adaptive.np_factory_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:05:37.447443+00:00
-- url     : https://prove2.me/theorems/b4435474-20ae-4b63-870e-38d73537a6d5
-- title:
--   Products of simulable functions
-- statement:
--   **Products of simulable functions (Nacu–Peres, Proposition 14(i)).**
--
--   Let $S\subseteq[0,1]$ and let $f,g\ge0$ on $S$. Suppose each of $f$ and $g$ can be simulated on $S$: there is a Bernoulli factory which, fed with $p$-coins for any $p\in S$, terminates almost surely, outputs $1$ with probability exactly $f(p)$ (respectively $g(p)$), and uses a uniformly bounded expected number of flips. Then the product $f\cdot g$ can also be simulated on $S$ with uniformly bounded expected cost.
--
--   The factory runs both factories and outputs $1$ exactly when both output $1$. Its cost is the sum of the two costs.
-- source:
--   Nacu, Peres, Fast simulation of new coins from old, Ann. Appl. Probab. 15(1A) 2005, arXiv:math/0309222, Proposition 14(i) (p.14)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Nacu–Peres 2005, **Proposition 14(i)** (p. 14): if `f` and `g` can be simulated on `S`,
so can `f · g` (simulate both, output 1 iff both output 1; the cost is `N_f + N_g`).
Bounded-expected-cost version; `S ⊆ [0,1]` and `f, g ≥ 0` on `S` make the statement meaningful
(`factoryTrue` is compared with `ENNReal.ofReal`, which truncates negative values). -/
theorem np_factory_mul (S : Set ℝ) (f g : ℝ → ℝ) (hS : S ⊆ Set.Icc 0 1)
    (hf : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hg : ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
        factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (g p) ∧
        factoryCost F p ≤ ENNReal.ofReal C)
    (hfg : ∀ p ∈ S, 0 ≤ f p ∧ 0 ≤ g p) :
    ∃ (F : CoinFactory) (C : ℝ), ∀ p ∈ S,
      factoryTerminates F p ∧ factoryTrue F p = ENNReal.ofReal (f p * g p) ∧
      factoryCost F p ≤ ENNReal.ofReal C := by
  sorry

end IncoherentPurity.Adaptive
