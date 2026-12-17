-- Prove2me | Theorems.hex_61.hex_15.Thm_BKMultiUnit_corollary_4_3
-- name    : BKMultiUnit.corollary_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:28:10.782477+00:00
-- url     : https://prove2.me/theorems/6115e84e-6a05-5db5-b487-d447fef561fd
-- title:
--   Corollary 4.3 — lower bound on the Γ = 1 asymptotic competition complexity (corrected: atom-tolerant class)
-- statement:
--   **Corollary 4.3.** For any $\lambda\in[0,1]$ and $\alpha\in(0,1]$,
--   $$\liminf_{n\to\infty}\frac{\mathrm{CC}(\lceil\alpha n\rceil,n,\mathcal F_{(\lambda\text{-Reg})},1)}{n}\ \ge\ \left(\alpha\left(\frac{\lambda}{\alpha}(1-\lambda)^{\frac{1-\lambda}{\lambda}}+1\right)^{\frac1\lambda}-1\right)^+\cdot\mathbb 1\left\{\alpha\ge(1-\lambda)^{\frac1\lambda}\right\},$$
--   stated as follows: for every $c$ below the right-hand side, eventually $c\,n\le\mathrm{CC}(\lceil\alpha n\rceil,n,\mathcal F_{(\lambda\text{-Reg})},1)$ (an infinite CC is allowed). For $\lambda=0$ the right-hand side is its limit $\bigl(\alpha e^{1/(e\alpha)}-1\bigr)^+\mathbb 1\{\alpha\ge1/e\}$.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - reading: CC_(∞)(α, F_(λ-Reg), 1) ≥ value, where CC_(∞) is a limit that Theorem 4.2 does not establish at Γ = 1 → liminf_n CC(⌈αn⌉, n, F_(λ-Reg), 1)/n ≥ value, as: ∀ c < value, eventually c·n ≤ CC (in ℝ≥0∞); reason: the printed inequality presupposes a limit that need not exist; the paper's argument (CC non-decreasing in Γ, then Γ → 1 in Theorem 4.2) proves exactly the liminf form, which equals the printed inequality whenever the limit exists
--   - encoding: the formula for λ ∈ [0,1], λ = 0 read as the limit λ → 0 (footnote 8) → the formula for λ ∈ (0,1] plus a separate λ = 0 clause (α e^{1/(eα)} − 1)^+ 1{α ≥ 1/e}; reason: Lean's rpow at λ = 0 (1/0 = 0) is not the paper's limit; the printed λ = 0 form is that limit, so every printed clause is stated
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC = min{k ∈ ℕ : …}, ∞ if no k works; revenues are expectations → compComplexity / ccSL in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ enters as ENNReal.ofReal Γ; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Corollary 4.3, p. 18

import Mathlib
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass

open MeasureTheory Filter
open scoped ENNReal

namespace BKMultiUnit

/-- **Corollary 4.3** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Corollary 4.3, p. 18 (PDF p. 18)).
For any `λ ∈ [0, 1]` and `α ∈ (0, 1]`,
`CC_(∞)(α, F_(λ-Reg), 1) ≥ (α ((λ/α) (1 − λ)^{(1−λ)/λ} + 1)^{1/λ} − 1)^+ · 1{α ≥ (1 − λ)^{1/λ}}`.

Formalization Note. Theorem 4.2 does not cover `Γ = 1`, and the limit defining `CC_(∞)(α, ·, 1)` need
not exist; the paper's argument (monotonicity in `Γ`, then `Γ → 1`) proves the `liminf` form, which
is stated: `liminf_{n→∞} CC(⌈α n⌉, n, F_(λ-Reg), 1)/n ≥ value`, i.e. for every `c < value`, eventually
`c · n ≤ CC(⌈α n⌉, n, F_(λ-Reg), 1)` (compared in `ℝ≥0∞`, `CC = ∞` allowed). It implies the printed
inequality whenever the limit exists. `λ ∈ (0, 1]` uses the printed formula; `λ = 0` is its limit
(footnote 8), `(α e^{1/(eα)} − 1)^+ · 1{α ≥ 1/e}` (Theorem 4.2's MHR form at `Γ = 1`). -/
theorem corollary_4_3 (α : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1, ∀ c : ℝ,
      c < max (α * (lam / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
          (if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0) →
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * n) ≤ ((compComplexity ⌈α * n⌉₊ n (lambdaRegClass lam) 1 : ℕ∞) : ℝ≥0∞)) ∧
    (∀ c : ℝ,
      c < max (α * Real.exp (1 / (Real.exp 1 * α)) - 1) 0 *
          (if 1 / Real.exp 1 ≤ α then 1 else 0) →
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (c * n) ≤ ((compComplexity ⌈α * n⌉₊ n (lambdaRegClass 0) 1 : ℕ∞) : ℝ≥0∞)) := by sorry

end BKMultiUnit
