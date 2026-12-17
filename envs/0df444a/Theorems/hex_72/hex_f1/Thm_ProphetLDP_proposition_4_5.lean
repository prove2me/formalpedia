-- Prove2me | Theorems.hex_72.hex_f1.Thm_ProphetLDP_proposition_4_5
-- name    : ProphetLDP.proposition_4_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:57.980457+00:00
-- url     : https://prove2.me/theorems/72f1799c-4aed-5bca-8927-d9242fd5ac9b
-- title:
--   Proposition 4.5 — interactive LDP mechanisms give no advantage: W^{(n),I}_ε = W_ε
-- statement:
--   Let $\varepsilon\ge0$ and $X\in\mathcal C_n$. If each mechanism $Q_i$ may depend on the history $H_i=(Z_1,\dots,Z_{i-1})$ (and is $\varepsilon$-LDP in the value for every history), the optimal stopping value $\mathcal W^{(n),I}_\varepsilon(X)$ over this enlarged class equals the non-interactive value: $\mathcal W^{(n),I}_\varepsilon(X)=\mathcal W_\varepsilon(X)$.
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: X = X_{1:n} with joint law F_1 ⊗ ⋯ ⊗ F_n, agents 1..n → F : Fin n → Measure ℝ≥0 (0-based positions), values built on the product law; reason: the paper notes every value depends only on the laws (p. 5); same instances
--   - encoding: Q_i may depend on H_i = (Z_1, …, Z_{i−1}) → Q i : Kernel ((Fin i → Ω) × ℝ≥0) Ω, ε-LDP in the value for every history (IsInteractiveLDP), run built forward (interLaw); reason: the interactive class of §4.4; one output space Ω : Type as for W
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 4.5, p. 12

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_39.hex_8f.Def_ProphetLDP_Winter

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 4.5** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 4.5, p. 12, PDF 13).

"Suppose that we allow for each mechanism `Q_i` to depend on the history `H_i = (Z_1, …, Z_{i−1})`, and denote
by `W^{(n),I}_ε(X)` the (weakly larger) optimal stopping value for this enlarged space of mechanisms. This
provides no advantage compared to non-interactive mechanisms: `W^{(n),I}_ε(X) = W_ε(X)`."

**Formalization Note.** `Winter ε F` is `W^{(n),I}_ε(X)`: interactive kernels `Q_i(· | z_{<i}, x)`,
`ε`-LDP in `x` for every history (`Def_ProphetLDP_Winter`). `X ∈ C_n`, `ε ≥ 0` (§3.3). -/
theorem proposition_4_5 (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) :
    Winter ε F = W ε F := by sorry

end ProphetLDP
