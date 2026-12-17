-- Prove2me | Theorems.hex_a4.hex_cf.Thm_ProphetLDP_lemma_6_5
-- name    : ProphetLDP.lemma_6_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:02.01241+00:00
-- url     : https://prove2.me/theorems/a4cfb471-dff8-5cc2-bdeb-e5671abf5aef
-- title:
--   Lemma 6.5 — replacing the last two variables by the long shot L_α loses at most a factor (1 − α)
-- statement:
--   Let $\varepsilon\ge0$, $n\ge3$, $X_1,\dots,X_n$ independent non-negative values with finite means, $\lambda=\mathcal W_\varepsilon(X_{2:n})$ and $\alpha\in(0,\tfrac12)$. Let $L_\alpha=\mathcal W_\varepsilon(X_{n-1},X_n)/\alpha$ with probability $\alpha$ and $0$ otherwise, independent of the rest. Then
--   $$\frac{\mathcal W_\varepsilon(\lambda,X_{2:n})}{\mathcal L_\varepsilon(\lambda,X_{2:n})}\ \ge\ \frac{\mathcal W_\varepsilon(\lambda,X_{2:n-2},L_\alpha)}{\mathcal L_\varepsilon(\lambda,X_{2:n-2},L_\alpha)}\,(1-\alpha).$$
--
--   Differences from the source:
--   - reading: any random variables X_1, …, X_n over R_+ (n unquantified) → InClass F (independent, finite means), n = k + 3 ≥ 3; reason: W_ε and L_ε are defined for independent instances of C_n; X_{n−1}, X_n must exist besides X_1
--   - encoding: X = X_{1:n} with joint law F_1 ⊗ ⋯ ⊗ F_n, agents 1..n → F : Fin n → Measure ℝ≥0 (0-based positions), values built on the product law; reason: the paper notes every value depends only on the laws (p. 5); same instances
--   - encoding: (λ, X_{2:n−2}, L_α) and ratios → H = Fin.snoc (Fin.cons (dirac λ) (F 1, …, F k)) (longShot α a), a = W ε (F (k+1), F (k+2)); divisions in [0, ∞]; reason: 0-based indices; ratios as in Lemma 6.4
--   - encoding: max over mechanisms Q ∈ Q_ε (and over stopping rules) → supremum (⨆) in [0, ∞] over ε-LDP Markov kernels into any measurable space Ω : Type, one Ω shared by all users; reason: a family of output spaces embeds in its disjoint union; attainment is stated where the paper claims it
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Lemma 6.5, p. 17

import Mathlib
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_2e.hex_86.Def_ProphetLDP_L
import Definitions.hex_fa.hex_b4.Def_ProphetLDP_twoPoint

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-- **Lemma 6.5** (Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local
Differential Privacy*, arXiv:2606.21524v1, Lemma 6.5, p. 17, PDF 18).

"For any random variables `X_1, …, X_n` over `R_+`, let `λ = W_ε(X_{2:n})`. For any `α ∈ (0, ½)`, it holds that
`W_ε(λ, X_{2:n})/L_ε(λ, X_{2:n}) ≥ W_ε(λ, X_{2:n−2}, L_α)/L_ε(λ, X_{2:n−2}, L_α) (1 − α)` where
`L_α = W_ε(X_{n−1}, X_n)/α` with probability `α`, `0` otherwise."

**Formalization Note.**
* `n = k + 3 ≥ 3`, so that `X_{n−1}, X_n` exist after `X_1` (`X_{2:n−2}` is empty for `n = 3`).
  0-based: `X_{2:n}` is `Fin.tail F`; `X_{2:n−2}` is `F 1, …, F k`; `(X_{n−1}, X_n)` is `(F (k+1), F (k+2))`.
* `(λ, X_{2:n})` is `G` (first law the point mass at `λ`), `(λ, X_{2:n−2}, L_α)` is `H`, of length
  `n − 1`, whose last law is the long shot `longShot α a`, `a = W_ε(X_{n−1}, X_n)`, independent of the
  rest (every instance is a product law). `λ` and `a` are finite; `toNNReal` only fixes types.
* "Any random variables" is read as the paper's setting: independent, non-negative, finite means
  (`InClass`), since `W_ε` and `L_ε` are defined on such instances; `ε ≥ 0`.
* Ratios are divisions in `[0, ∞]` (see Lemma 6.4); the factor `1 − α` multiplies the right ratio. -/
theorem lemma_6_5 (ε : ℝ) (hε : 0 ≤ ε) {k : ℕ} (F : Fin (k + 3) → Measure ℝ≥0)
    (hF : InClass F) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let lam : ℝ≥0 := (W ε (Fin.tail F)).toNNReal
    let G : Fin (k + 3) → Measure ℝ≥0 := Fin.cons (Measure.dirac lam) (Fin.tail F)
    let a : ℝ≥0∞ := W ε ![F ⟨k + 1, by omega⟩, F ⟨k + 2, by omega⟩]
    let H : Fin (k + 2) → Measure ℝ≥0 :=
      Fin.snoc (Fin.cons (Measure.dirac lam) (fun j : Fin k => F ⟨j.val + 1, by omega⟩))
        (longShot α a)
    ENNReal.ofReal (1 - α) * (W ε H / Lε ε H) ≤ W ε G / Lε ε G := by sorry

end ProphetLDP
