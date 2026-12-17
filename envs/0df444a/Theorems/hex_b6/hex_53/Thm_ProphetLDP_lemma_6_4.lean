-- Prove2me | Theorems.hex_b6.hex_53.Thm_ProphetLDP_lemma_6_4
-- name    : ProphetLDP.lemma_6_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:50.452615+00:00
-- url     : https://prove2.me/theorems/b6537858-be66-5816-ac93-f2fadf72c374
-- title:
--   Lemma 6.4 — replacing X_1 by the constant λ = W_ε(X_{2:n}) does not increase W_ε/L_ε
-- statement:
--   Let $\varepsilon\ge0$, $n\ge1$ and $X_1,\dots,X_n$ independent non-negative values with finite means. With $\lambda=\mathcal W_\varepsilon(X_{2:n})$,
--   $$\frac{\mathcal W_\varepsilon(X_{1:n})}{\mathcal L_\varepsilon(X_{1:n})}\ \ge\ \frac{\mathcal W_\varepsilon(\lambda,X_{2:n})}{\mathcal L_\varepsilon(\lambda,X_{2:n})},$$
--   where $(\lambda,X_{2:n})$ has first value the constant $\lambda$.
--
--   Differences from the source:
--   - reading: any independent random variables X_1, …, X_n over R_+ → InClass F (finite means), n = k + 1 ≥ 1; reason: W_ε and L_ε are studied on C_n; for n = 1, X_{2:n} is empty and λ = 0
--   - encoding: X = X_{1:n} with joint law F_1 ⊗ ⋯ ⊗ F_n, agents 1..n → F : Fin n → Measure ℝ≥0 (0-based positions), values built on the product law; reason: the paper notes every value depends only on the laws (p. 5); same instances
--   - encoding: ratios W_ε/L_ε → divisions in [0, ∞]; reason: values are finite; a zero denominator arises only from identically zero instances, where 0/0 = 0 makes the inequality trivial (if L_ε(X) = 0 both sides are 0)
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Lemma 6.4, p. 17

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Lemma 6.4** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Lemma 6.4, p. 17, PDF 18).

"For any independent random variables `X_1, …, X_n` over `R_+`, let `λ = W_ε(X_{2:n})`. It holds that
`W_ε(X_{1:n})/L_ε(X_{1:n}) ≥ W_ε(λ, X_{2:n})/L_ε(λ, X_{2:n})`."

**Formalization Note.**
* `n = k + 1 ≥ 1`; `Fin.tail F` is `X_{2:n}` (empty for `n = 1`, where `λ = W_ε() = 0`). The
  instance `(λ, X_{2:n})` replaces the first law by the point mass at the constant `λ`
  (`Fin.cons (dirac λ) (Fin.tail F)`). `λ` is finite (at most `Σ_{i ≥ 2} E[X_i]`), so `toNNReal`
  only fixes its type.
* The variables have finite means (`InClass`, the class `C_n` in which `W_ε` and `L_ε` are studied)
  and `ε ≥ 0` (§3.3).
* Ratios are divisions in `[0, ∞]` of finite values. A zero denominator occurs only when every value
  is `0` a.s. on that side; there `0/0 = 0`, and the inequality is then the trivial `0 ≤ ·` or
  `· ≤ 0/0` with both sides `0` (if `L_ε(X_{1:n}) = 0` then all `X_i = 0` a.s., `λ = 0`, and both
  instances are identically zero). -/
theorem lemma_6_4 (ε : ℝ) (hε : 0 ≤ ε) {k : ℕ} (F : Fin (k + 1) → Measure ℝ≥0)
    (hF : InClass F) :
    let lam : ℝ≥0 := (W ε (Fin.tail F)).toNNReal
    let G : Fin (k + 1) → Measure ℝ≥0 := Fin.cons (Measure.dirac lam) (Fin.tail F)
    W ε G / Lε ε G ≤ W ε F / Lε ε F := by sorry

end ProphetLDP
