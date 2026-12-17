-- Prove2me | Theorems.hex_a8.hex_9b.Thm_ProphetLDP_remark_1
-- name    : ProphetLDP.remark_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:02.030685+00:00
-- url     : https://prove2.me/theorems/a89bd5cd-4dcc-50ef-b483-00d3357b63c5
-- title:
--   Remark 1 — the same worst-case ratio C_ε against the binary private prophet B_ε (corrected: n ≥ 2, ratio 1 at n = 1)
-- statement:
--   Let $\varepsilon\ge0$ and $\mathcal B_\varepsilon(X)$ be the value of an optimal private prophet restricted to binary mechanisms. For every $n\ge2$,
--   $$\inf_{X\in\mathcal C_n}\frac{\mathcal W_\varepsilon(X)}{\mathcal B_\varepsilon(X)}=C_\varepsilon=\frac{1+e^{-\varepsilon}}{2},$$
--   and for $n=1$ the infimum is $1$.
--
--   Differences from the source:
--   - correction: inf_{X∈C_n} W_ε/B_ε = C_ε (for all n ∈ N*, inherited from Theorem 6.3) → = C_ε for every n ≥ 2, and = 1 for n = 1; reason: for n = 1 the online agent and the binary prophet both earn E[X_1] (the proof of Theorem 6.3, PDF 30, computes ratio 1 at n = 1), so the infimum is 1 ≠ C_ε when ε > 0. Excluded case: n = 1, stated separately
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: inf_{X ∈ C_n} W_ε(X)/Bε ε(X) → ratioInf n (W ε) Bε ε: infimum over InClass F with Bε ε F ≠ 0 of the [0, ∞] ratio; reason: the ratio is defined only when Bε ε(X) > 0; Bε ε(X) = 0 only when every X_i = 0 a.s.
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Remark 1, p. 18

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Remark 1** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Remark 1, p. 18, PDF 19), corrected at `n = 1`.

"A consequence of Theorem 6.3 is that the performance of `W_ε(X)` relative to a private prophet that is
restricted to binary mechanisms is also given by `C_ε` in the worst case. Specifically, let `B_ε(X)` denote the
performance of an optimal binary private prophet on instance `X`. … `inf_{X∈C_n} W_ε(X)/B_ε(X) = C_ε`."

**Formalization Note.** `Bε ε` is the optimal private prophet restricted to binary mechanisms
(`Q_{ε,B}`, kernels into `Bool`). `ε ≥ 0` (§6). The same correction as Theorem 6.3: for `n = 1` the
online agent and the binary prophet both earn `E[X_1]`, so the infimum is `1`; the remark's value `C_ε`
is stated for every `n ≥ 2`. -/
theorem remark_1 (ε : ℝ) (hε : 0 ≤ ε) :
    (∀ n : ℕ, 2 ≤ n → ratioInf n (W ε) (Bε ε) = ENNReal.ofReal ((1 + Real.exp (-ε)) / 2)) ∧
      ratioInf 1 (W ε) (Bε ε) = 1 := by sorry

end ProphetLDP
