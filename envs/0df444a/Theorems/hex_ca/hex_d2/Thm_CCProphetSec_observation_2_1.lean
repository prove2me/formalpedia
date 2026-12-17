-- Prove2me | Theorems.hex_ca.hex_d2.Thm_CCProphetSec_observation_2_1
-- name    : CCProphetSec.observation_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:52.309485+00:00
-- url     : https://prove2.me/theorems/cad29993-e4fb-52c2-aa03-52fd698ab9f3
-- title:
--   Observation 2.1 — Pr[T ≥ t_i | t_i = t] ≥ Pr[T ≥ t] for threshold algorithms
-- statement:
--   For every measurable threshold function $\tau$, every instance, every reward $i$ and every $t\in[0,1)$, the stopping time $T$ of $\mathrm{ALG}_\tau$ (accept the first $V>\tau(t)$; $T=1$ if nothing is selected) satisfies
--   $$\Pr[T\ge t_i\mid t_i=t]\ \ge\ \Pr[T\ge t].$$
--
--   Differences from the source:
--   - encoding: every instance F_1, …, F_n and i ∈ [n] → every n, k, laws F : Fin n → Measure ℝ≥0 with k copies each, and a reward e : Fin n × Fin k; reason: every finite family of independent rewards with uniform times is such an input (k = 1), and every k-copy input is an instance
--   - encoding: Pr[· | t_i = t], conditioning on a null event → the probability under inputLawFix n k F e t, the input law with t_e fixed to t; reason: the canonical regular conditional law of the product model
--   - encoding: τ : [0, 1] → ℝ≥0; ALG_τ → τ : ℝ → ℝ≥0 measurable; timeRule τ (fun _ => 1); reason: only [0, 1] matters; u ≡ 1 accepts exactly V > τ(t) almost surely
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Observation 2.1, p. 9

import Mathlib
import Definitions.hex_25.hex_6d.Def_CCProphetSec_inputLaw
import Definitions.hex_da.hex_54.Def_CCProphetSec_inputLawFix
import Definitions.hex_56.hex_65.Def_CCProphetSec_stopTime
import Definitions.hex_66.hex_b6.Def_CCProphetSec_timeRule

open MeasureTheory
open scoped NNReal

namespace CCProphetSec

/-- **Observation 2.1** (Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Observation 2.1, p. 9, PDF 9).

"For every threshold function `τ : [0, 1] → R≥0`, every instance defined by `F_1, …, F_n`, for
every `i ∈ [n]`, and `t ∈ [0, 1)`, it holds that `Pr[T ≥ t_i | t_i = t] ≥ Pr[T ≥ t]`."

Here `T` is the stopping time of `ALG_τ` (`T = 1` if nothing is selected, p. 8).

**Formalization Note.**
* `ALG_τ` is `timeRule τ (fun _ => 1)`: accept `V_e > τ(t_e)` (the mark never exceeds `1` a.s.).
* An instance is any finite family of independent rewards with uniform arrival times; it is written
  as `n` laws with `k` copies each (`k = 1` is the plain instance `F_1, …, F_n`; every
  `k`-copy input is itself an instance with `n·k` rewards), and the reward `e` plays the role of
  `i`.
* `Pr[T ≥ t_i | t_i = t]` is computed under `inputLawFix`, the input law with `t_e` fixed to
  `t` (the conditional law given the null event `t_e = t`).
* `τ` is any measurable function on `ℝ` (only `[0, 1]` matters), not necessarily
  non-increasing. -/
theorem observation_2_1 (τ : ℝ → ℝ≥0) (hτ : Measurable τ) (n k : ℕ)
    (F : Fin n → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (F i)] (e : Fin n × Fin k) (t : ℝ)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    inputLaw n k F {x | t ≤ stopTime (timeRule τ (fun _ => 1)) x} ≤
      inputLawFix n k F e t {x | (x e).1 ≤ stopTime (timeRule τ (fun _ => 1)) x} := by sorry

end CCProphetSec
