-- Prove2me | Theorems.hex_ca.hex_44.Thm_ProphetLDP_corollary_5_5
-- name    : ProphetLDP.corollary_5_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:55.011099+00:00
-- url     : https://prove2.me/theorems/ca447db2-b694-5643-81fa-38464f0f3960
-- title:
--   Corollary 5.5 — per-user budgets: inf W_ε/V = 1/(1+Σ_{i<n} e^{−ε_i}) (corrected: n ≥ 1)
-- statement:
--   For every $n\ge1$ and privacy levels $\boldsymbol\varepsilon=(\varepsilon_1,\dots,\varepsilon_n)\ge0$, where user $i$ must use an $\varepsilon_i$-LDP mechanism,
--   $$\inf_{X\in\mathcal C_n}\frac{\mathcal W_{\boldsymbol\varepsilon}(X)}{\mathcal V(X)}=\frac{1}{1+\sum_{i\in[n-1]}e^{-\varepsilon_i}}.$$
--
--   Differences from the source:
--   - correction: for all n ∈ N → n ≥ 1; reason: at n = 0 the class C_0 has no variable, every value is 0 and the ratio is undefined; Theorem 5.1, of which this is the per-user version, is stated for n ∈ N* and the proof (B.3) is 'essentially identical'. Excluded case: n = 0 only
--   - reading: C_n: 'positive' independent random variables with finite expectation (p. 7) → InClass F: independent (product law) non-negative values, laws on ℝ≥0 with finite mean; reason: Table 1 (p. 4) says non-negative, the proofs take infima over Δ(R+) (PDF 30) and every extremal instance takes the value 0
--   - encoding: Σ_{i∈[n−1]} e^{−ε_i} → sum over 0-based i with i.val + 1 < n; reason: index shift only
--   - encoding: inf_{X ∈ C_n} W_ε(X)/V(X) → ratioInf n (W ε) V: infimum over InClass F with V F ≠ 0 of the [0, ∞] ratio; reason: the ratio is defined only when V(X) > 0; V(X) = 0 only when every X_i = 0 a.s.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Corollary 5.5, p. 13

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Corollary 5.5** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Corollary 5.5, p. 13, PDF 14).

"For all `n ∈ N` and possibly distinct privacy levels `ε = (ε_1, …, ε_n) ≥ 0`,
`inf_{X∈C_n} W_ε(X)/V(X) = 1/(1 + Σ_{i∈[n−1]} e^{−ε_i})` (18)."

**Formalization Note.** `Wvec εs` is the optimal stopping value when user `i` must use an
`εs i`-LDP mechanism. Positions are 0-based, so `i ∈ [n − 1]` (the first `n − 1` users) is
`i.val + 1 < n`. The printed `n ∈ N` is read as `n ≥ 1`: `C_0` has no instance with a non-zero
denominator, and the paper's own convention (`N*`, Theorem 5.1) is `n ≥ 1`. -/
theorem corollary_5_5 (n : ℕ) (hn : 1 ≤ n) (εs : Fin n → ℝ) (hεs : ∀ i, 0 ≤ εs i) :
    ratioInf n (Wvec εs) V =
      ENNReal.ofReal
        (1 / (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < n), Real.exp (-εs i))) := by sorry

end ProphetLDP
