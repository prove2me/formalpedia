-- Prove2me | Theorems.hex_c5.hex_0d.Thm_CCProphetSec_theorem_C_1
-- name    : CCProphetSec.theorem_C_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:09.277701+00:00
-- url     : https://prove2.me/theorems/c50d97d4-3e4e-53ba-b877-6bc60b94e398
-- title:
--   Theorem C.1 — activation-based algorithms: competition complexity Θ(ln(1/ε)/ln ln(1/ε))
-- statement:
--   There are absolute constants $c,C,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ the $(1-\varepsilon)$-competition complexity $k$ of activation-based algorithms exists and
--   $$c\,\frac{\ln(1/\varepsilon)}{\ln\ln(1/\varepsilon)}\ \le\ k\ \le\ C\,\frac{\ln(1/\varepsilon)}{\ln\ln(1/\varepsilon)}.$$
--
--   Differences from the source:
--   - encoding: Θ/O/Ω of the competition complexity as ε → 0 → explicit absolute constants c, C > 0 and ε₀ > 0 with the bound for every ε ∈ (0, ε₀]; the competition complexity as the predicate IsCompetitionComplexity (smallest positive k that works, existence included); reason: Θ as ε → 0⁺ means exactly such constants; the predicate avoids sInf ∅ = 0
--   - encoding: activation: reward (i, j) with value v at time t is activated with probability g^v_{i,j}(t), independently → accept iff U_e < g e V_e t_e with the reward's own uniform mark; g e measurable in (v, t), values in [0, 1], defined for every v ≥ 0; reason: same activation law; values outside the support have probability zero; measurability is needed for the expectation
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Theorem C.1, p. 21

import Mathlib
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_0b.hex_55.Def_CCProphetSec_IsActivation

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Theorem C.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Theorem C.1, p. 21, PDF 21).

"The `(1 − ε)`-competition complexity of the class of activation-based algorithms is
`Θ(ln(1/ε) / ln ln(1/ε))`."

**Formalization Note.** `Θ` is as `ε → 0⁺`: absolute `0 < c`, `0 < C`, `ε₀ > 0` such that for every
`ε ∈ (0, ε₀]` the competition complexity of `IsActivation` exists and lies in
`[c·f(ε), C·f(ε)]`, `f(ε) = ln(1/ε)/ln ln(1/ε)`. Activation uses the reward's own uniform mark
(`IsActivation`); instances are arbitrary laws on `[0, ∞)`. -/
theorem theorem_C_1 :
    ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity IsActivation ε k ∧
        c * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) ≤ k ∧
        (k : ℝ) ≤ C * (Real.log (1 / ε) / Real.log (Real.log (1 / ε))) := by sorry

end CCProphetSec
