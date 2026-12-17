-- Prove2me | Theorems.hex_c5.hex_6d.Thm_CCProphetSec_lemma_2_1
-- name    : CCProphetSec.lemma_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:53.101129+00:00
-- url     : https://prove2.me/theorems/c56d0ac2-9e55-5b96-a92e-04531e4814d0
-- title:
--   Lemma 2.1 — p_τ(t, F₁ · F₂) ≤ p_τ(t, F₁, F₂)
-- statement:
--   For every measurable threshold function $\tau$, probability laws $F_1,F_2$ on $[0,\infty)$ and $t\in[0,1]$,
--   $$p_\tau(t,F_1\cdot F_2)\ \le\ p_\tau(t,F_1,F_2),$$
--   where $F_1\cdot F_2$ is the law of the maximum of independent samples from $F_1$ and $F_2$.
--
--   Differences from the source:
--   - encoding: τ : [0, 1] → ℝ≥0, every threshold function; t unspecified → τ : ℝ → ℝ≥0 measurable; t ∈ [0, 1]; reason: only τ on [0, t] ⊆ [0, 1] is used; p_τ is defined for t ∈ [0, 1] and needs τ measurable to be a probability
--   - encoding: p_τ(t, D) for a distribution D → pTau τ t (cdfOf D): p_τ takes the CDF; reason: the paper identifies distributions with CDFs (p. 8) and p_τ depends only on the CDF
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Lemma 2.1, p. 8

import Mathlib
import Definitions.hex_74.hex_9a.Def_CCProphetSec_pTauFam
import Definitions.hex_9f.hex_b7.Def_CCProphetSec_cdfOf
import Definitions.hex_bc.hex_f5.Def_CCProphetSec_maxLaw

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Lemma 2.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Lemma 2.1, p. 8, PDF 8; proof in Appendix B, p. 20).

"For every threshold function `τ : [0, 1] → R≥0`, and distributions `F_1, F_2`, it holds that
`p_τ(t, F_1 · F_2) ≤ p_τ(t, F_1, F_2)`."

**Formalization Note.**
* `F_1 · F_2` is `maxLaw ![F₁, F₂]`, the law of the maximum of independent samples (p. 8);
  `p_τ` takes CDFs (`cdfOf`), as the paper identifies a distribution with its CDF.
* `t ∈ [0, 1]` (Section 2.1 introduces `p_τ` for `t ∈ [0, 1]`). `τ` is any measurable function
  (only its values on `[0, 1]` matter); it need not be non-increasing, as the lemma says "for every
  threshold function". -/
theorem lemma_2_1 (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (F₁ F₂ : Measure ℝ≥0)
    [IsProbabilityMeasure F₁] [IsProbabilityMeasure F₂] (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pTau τ t (cdfOf (maxLaw ![F₁, F₂])) ≤ pTauFam τ t ![cdfOf F₁, cdfOf F₂] := by sorry

end CCProphetSec
