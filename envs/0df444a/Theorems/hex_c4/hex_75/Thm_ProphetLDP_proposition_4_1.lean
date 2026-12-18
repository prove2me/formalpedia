-- Prove2me | Theorems.hex_c4.hex_75.Thm_ProphetLDP_proposition_4_1
-- name    : ProphetLDP.proposition_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:31.147477+00:00
-- url     : https://prove2.me/theorems/c475b3b2-a36a-5109-aa8c-d3c69882bf1d
-- title:
--   Proposition 4.1 — LDP backward dynamic programming: W_ε(X) = 𝒲_1(X)
-- statement:
--   Let $\varepsilon\ge0$ and $X\in\mathcal C_n$. Define $\mathcal W_{n+1}(X)=0$ and, for $i\in[n]$, $\mathcal W_i(X)=\max_{Q_i\in\mathcal Q_\varepsilon}\mathbb E[\max(\mathbb E[X_i\mid Z_i],\mathcal W_{i+1}(X))]$ (eq. (10)). Then $\mathcal W_\varepsilon(X)=\mathcal W_1(X)$.
--
--   Differences from the source:
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: X = X_{1:n} with joint law F_1 ⊗ ⋯ ⊗ F_n, agents 1..n → F : Fin n → Measure ℝ≥0 (0-based positions), values built on the product law; reason: the paper notes every value depends only on the laws (p. 5); same instances
--   - encoding: 𝒲_i, i ∈ [n+1], 1-based → calW ε F i = 𝒲_{i+1} (0-based), so 𝒲_1 = calW ε F 0; reason: index shift only
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
--   - encoding: real expectations and ratios → lower integrals and ratios in [0, ∞] (ℝ≥0∞), constants embedded by ENNReal.ofReal; reason: all values are finite under InClass, so these are the real quantities
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Proposition 4.1, p. 9

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_d2.hex_91.Def_ProphetLDP_J

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Proposition 4.1** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Proposition 4.1, p. 9, PDF 10).

"Let `ε ≥ 0`, and define the sequence `(𝒲_i(X))_{i∈[n]}` as `𝒲_{n+1}(X) = 0` and for `i ∈ [n]`,
`𝒲_i(X) = max_{Q_i∈Q_ε} E[max(E[X_i | Z_i], 𝒲_{i+1}(X))]` (10). Then, `W_ε(X) = 𝒲_1(X)`."

**Formalization Note.** `X ∈ C_n` is `InClass F`. `calW ε F 0` is `𝒲_1(X)` (0-based shift; see
`Def_ProphetLDP_J`), with `max_{Q_i ∈ Q_ε}` read as a supremum over mechanisms with any output space.
`W ε F` is eq. (7). For `n = 0` both sides are `0`. -/
theorem proposition_4_1 (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0)
    (hF : InClass F) :
    W ε F = calW ε F 0 := by sorry

end ProphetLDP
