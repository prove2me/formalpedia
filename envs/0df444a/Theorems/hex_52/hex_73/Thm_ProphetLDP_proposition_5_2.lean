-- Prove2me | Theorems.hex_52.hex_73.Thm_ProphetLDP_proposition_5_2
-- name    : ProphetLDP.proposition_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:30.698022+00:00
-- url     : https://prove2.me/theorems/5273f54f-210b-5e8b-9ca4-1aed34df811d
-- title:
--   Proposition 5.2 — uniform lower bound W_ε(X) ≥ e^ε/(n−1+e^ε) · V(X)
-- statement:
--   For every $n\ge1$, $\varepsilon\ge0$ and $X\in\mathcal C_n$,
--   $$\mathcal W_\varepsilon(X)\ \ge\ \frac{e^\varepsilon}{n-1+e^\varepsilon}\,\mathcal V(X).$$
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: X = X_{1:n} with joint law F_1 ⊗ ⋯ ⊗ F_n, agents 1..n → F : Fin n → Measure ℝ≥0 (0-based positions), values built on the product law; reason: the paper notes every value depends only on the laws (p. 5); same instances
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 5.2, p. 12

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 5.2** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 5.2, p. 12, PDF 13).

"For all `n ∈ N*`, `ε ≥ 0`, and `X ∈ C_n`, we have `W^{(n)}_ε(X) ≥ e^ε/(n − 1 + e^ε) · V(X)`."

**Formalization Note.** `X ∈ C_n` is `InClass F`; values in `[0, ∞]` (finite under `InClass`); the
constant `e^ε/(n − 1 + e^ε)` is a positive real, embedded by `ENNReal.ofReal`. -/
theorem proposition_5_2 (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) :
    ENNReal.ofReal (Real.exp ε / ((n : ℝ) - 1 + Real.exp ε)) * V F ≤ W ε F := by sorry

end ProphetLDP
