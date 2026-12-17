-- Prove2me | Theorems.hex_7a.hex_4a.Thm_CCProphetSec_theorem_4_1
-- name    : CCProphetSec.theorem_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:33:05.194498+00:00
-- url     : https://prove2.me/theorems/7a4a7ba4-a4bd-5e0f-901d-61f472f47364
-- title:
--   Theorem 4.1 — time-based threshold algorithms: competition complexity Θ(ln(1/ε)/ln ln(1/ε)), achieved by a blind algorithm
-- statement:
--   There are absolute constants $c,C,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$, with $f(\varepsilon)=\ln(1/\varepsilon)/\ln\ln(1/\varepsilon)$: the $(1-\varepsilon)$-competition complexity $k$ of time-based threshold algorithms exists and $c\,f(\varepsilon)\le k\le C\,f(\varepsilon)$; moreover some $k'\ge1$ with $k'\le C f(\varepsilon)$ and one measurable quantile function $\alpha:[0,1]\to[0,1)$, fixed before the instance, are such that the blind algorithm defined by $\alpha$ achieves $\mathbb E[\mathrm{ALG}]\ge(1-\varepsilon)\mathbb E[\mathrm{OPT}]$ on $k'$ copies of every instance.
--
--   Differences from the source:
--   - encoding: Θ/O/Ω of the competition complexity as ε → 0 → explicit absolute constants c, C > 0 and ε₀ > 0 with the bound for every ε ∈ (0, ε₀]; the competition complexity as the predicate IsCompetitionComplexity (smallest positive k that works, existence included); reason: Θ as ε → 0⁺ means exactly such constants; the predicate avoids sInf ∅ = 0
--   - reading: time-based threshold and blind algorithms: 'returns the first value exceeding τ' with all distributions assumed continuous 'without loss by allowing the algorithms to use randomization to break ties' (p. 8) → ties V = τ(t) are broken by the reward's independent uniform mark: accept iff (V, U) > (τ(t), u(t)) lexicographically; u ≡ 1 is the deterministic rule; reason: the paper's positive results are proved for continuous distributions and extended to all of Δ by this device; instances keep atoms (the hardness instances are point masses)
--   - encoding: τ, the tie level u and the blind quantile function α: arbitrary functions → τ, the tie level u and the blind quantile function α measurable; reason: needed for the expectation to be that of a random variable; every function the paper uses is measurable
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Theorem 4.1, p. 11

import Mathlib
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_9c.hex_29.Def_CCProphetSec_IsTimeThreshold
import Definitions.hex_b7.hex_91.Def_CCProphetSec_IsBlind

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Theorem 4.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Theorem 4.1, p. 11, PDF 11).

"The `(1 − ε)`-competition complexity of the class of time-based threshold algorithms is
`Θ(ln(1/ε) / ln ln(1/ε))`. Moreover, this can be achieved using a blind algorithm."

**Formalization Note.**
* `Θ` is as `ε → 0⁺`: absolute `0 < c`, `0 < C`, `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` the
  competition complexity of `IsTimeThreshold` exists and lies in `[c·f(ε), C·f(ε)]`,
  `f(ε) = ln(1/ε)/ln ln(1/ε)`.
* "Moreover": for every such `ε` there are `k ≥ 1` with `k ≤ C·f(ε)` and one measurable quantile
  function `α` mapping `[0, 1]` into `[0, 1)`, chosen before the instance, whose blind algorithm
  reaches `(1 − ε)·E[OPT]` on `k` copies of every instance. (Measurability of `α` keeps the blind
  algorithm inside the time-based threshold class; the paper's `α` of Section 4.1 is measurable.)
* Thresholds break ties with the reward's mark (p. 8); instances are arbitrary laws on `[0, ∞)`. -/
theorem theorem_4_1 :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      (∃ k : ℕ, IsCompetitionComplexity IsTimeThreshold ε k ∧
        c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε)))) ∧
      (∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ∧
        ∃ α : ℝ → ℝ, Measurable α ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ Set.Ico (0 : ℝ) 1) ∧
          Achieves (IsBlind α) ε k) := by sorry

end CCProphetSec
