-- Prove2me | Theorems.hex_49.hex_e2.Thm_CCProphetSec_lemma_5_1
-- name    : CCProphetSec.lemma_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:30:52.943726+00:00
-- url     : https://prove2.me/theorems/49e28e2a-822e-54e4-9a46-b79098ae579f
-- title:
--   Lemma 5.1 — general algorithms need only O(√ln(1/ε)) copies
-- statement:
--   There are $C,\varepsilon_0>0$ such that for every $\varepsilon\in(0,\varepsilon_0]$ the $(1-\varepsilon)$-competition complexity $k$ of general algorithms exists and $k\le C\sqrt{\ln(1/\varepsilon)}$.
--
--   Differences from the source:
--   - encoding: O(·) of the competition complexity as ε → 0 → explicit C, ε₀ > 0 and, for every ε ∈ (0, ε₀], a k with IsCompetitionComplexity and k ≤ C·√ln(1/ε); reason: O as ε → 0⁺; existence is asserted, so no sInf ∅ = 0 vacuity; every ε is covered, not only ε = e^{−ℓ²}
--   - encoding: general algorithms: decisions on 'all available information' with possibly random output → IsGeneral: measurable non-anticipating rules seeing identity, time, value and mark of every arrived reward; private randomness from the marks; reason: a uniform seed (the first arrival's mark) generates any private randomness; non-anticipation is the online constraint
--   - encoding: instances F ∈ Δ* = ⋃_n Δ^n, rewards V_{i,j}, i ∈ [n], j ∈ [k] → every n : ℕ and F : Fin n → Measure ℝ≥0 with each F i a probability measure; rewards indexed by Fin n × Fin k (0-based); reason: same instances; n = 0 has E[OPT] = 0 and holds for every nonempty class
--   - encoding: E[ALG], E[OPT] → lower Lebesgue integrals in [0, ∞] (ℝ≥0∞), factor ENNReal.ofReal (1 − ε); reason: values are non-negative; Δ has no finite-mean condition, so infinite expectations are allowed
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Lemma 5.1, p. 13

import Mathlib
import Definitions.hex_21.hex_a2.Def_CCProphetSec_IsCompetitionComplexity
import Definitions.hex_f6.hex_c2.Def_CCProphetSec_IsGeneral

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Lemma 5.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Lemma 5.1, p. 13, PDF 13).

"The `(1 − ε)`-competition complexity of the class of general algorithms is `O(√ln(1/ε))`."

**Formalization Note.**
* `O` is as `ε → 0⁺`: there are `C > 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` the
  competition complexity of `IsGeneral` exists and is at most `C·√ln(1/ε)`. Existence is part of
  the statement (no `sInf ∅ = 0` vacuity).
* Every `ε` in `(0, ε₀]` is covered, not only the proof's `ε = e^{−ℓ²}`.
* General algorithms are the measurable non-anticipating rules of `IsGeneral`. -/
theorem lemma_5_1 :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      ∃ k : ℕ, IsCompetitionComplexity IsGeneral ε k ∧
        (k : ℝ) ≤ C * Real.sqrt (Real.log (1 / ε)) := by sorry

end CCProphetSec
