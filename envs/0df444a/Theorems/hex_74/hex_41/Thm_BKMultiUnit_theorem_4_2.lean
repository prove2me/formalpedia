-- Prove2me | Theorems.hex_74.hex_41.Thm_BKMultiUnit_theorem_4_2
-- name    : BKMultiUnit.theorem_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:28:30.979335+00:00
-- url     : https://prove2.me/theorems/7441fbbd-f461-5e95-ba2d-a2e8ec31a467
-- title:
--   Theorem 4.2 — closed-form asymptotic competition complexity of VCG over λ-regular distributions, Γ < 1 (corrected: atom-tolerant class)
-- statement:
--   **Theorem 4.2 (Competition complexity in large market).** For any $\lambda\in[0,1]$, $\alpha\in(0,1]$ and $\Gamma\in(0,1)$, the limit $\mathrm{CC}_{(\infty)}(\alpha,\mathcal F_{(\lambda\text{-Reg})},\Gamma)=\lim_{n\to\infty}\mathrm{CC}(\lceil\alpha n\rceil,n,\mathcal F_{(\lambda\text{-Reg})},\Gamma)/n$ exists and
--   $$\mathrm{CC}_{(\infty)}(\alpha,\mathcal F_{(\lambda\text{-Reg})},\Gamma)=\left(\alpha\left(\frac{\lambda\Gamma}{\alpha}(1-\lambda)^{\frac{1-\lambda}{\lambda}}+1\right)^{\frac1\lambda}-1\right)^+\cdot\mathbb 1\left\{\alpha\ge(1-\lambda)^{\frac1\lambda}\right\}\quad(\lambda\in(0,1]).$$
--   For MHR distributions ($\lambda=0$), $\mathrm{CC}_{(\infty)}(\alpha,\mathcal F_{MHR},\Gamma)=\bigl(\alpha e^{\Gamma/(e\alpha)}-1\bigr)^+\cdot\mathbb 1\{\alpha\ge 1/e\}$. For regular distributions ($\lambda=1$), $\mathrm{CC}_{(\infty)}(\alpha,\mathcal F_{Reg},\Gamma)=(\Gamma+\alpha-1)^+$. Here $(x)^+=\max\{x,0\}$.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - encoding: "CC_(∞)(α, 𝓕, Γ) = value" with CC_(∞) ≜ lim_n CC(⌈αn⌉, n, 𝓕, Γ)/n → HasAsymptoticCC (fun n => CC(⌈αn⌉₊, n, 𝓕, Γ)) value: CC eventually finite and CC/n → value; reason: the competition complexity lies in ℕ∞; the limit can only exist as a real number if CC is eventually finite; same meaning
--   - encoding: the general formula for λ ∈ [0,1], with λ = 0 read as the limit λ → 0 (footnote 8, p. 15), and the printed MHR (λ = 0) and regular (λ = 1) forms → the general formula for λ ∈ (0, 1], plus separate clauses for the printed λ = 0 and λ = 1 forms; reason: Lean's rpow at λ = 0 (1/0 = 0) is not the paper's limit; the printed λ = 0 form is that limit, so every printed clause is stated
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC = min{k ∈ ℕ : …}, ∞ if no k works; revenues are expectations → compComplexity / ccSL in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ enters as ENNReal.ofReal Γ; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Theorem 4.2, pp. 17–18

import Mathlib
import Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_ec.hex_01.Def_BKMultiUnit_HasAsymptoticCC

open MeasureTheory

namespace BKMultiUnit

/-- **Theorem 4.2** (Competition complexity in large market; Babaioff, Feng and Luo,
arXiv:2602.11959v1, Theorem 4.2, pp. 17–18 (PDF pp. 17–18)). For any `λ ∈ [0, 1]`, `α ∈ (0, 1]` and
`Γ ∈ (0, 1)`,
`CC_(∞)(α, F_(λ-Reg), Γ) = (α ((λ Γ / α) (1 − λ)^{(1−λ)/λ} + 1)^{1/λ} − 1)^+ · 1{α ≥ (1 − λ)^{1/λ}}`;
for MHR (`λ = 0`) `CC_(∞)(α, F_MHR, Γ) = (α · e^{Γ/(eα)} − 1)^+ · 1{α ≥ 1/e}` and for regular
distributions (`λ = 1`) `CC_(∞)(α, F_Reg, Γ) = (Γ + α − 1)^+`. Here `(x)^+ = max{x, 0}`.

Formalization Note. `CC_(∞)(α, 𝓕, Γ) = L` is `HasAsymptoticCC (fun n => CC(⌈α n⌉, n, 𝓕, Γ)) L`
(eventually finite, and `CC/n → L`). The general formula is asserted for `λ ∈ (0, 1]`; at `λ = 0` the
paper reads every expression as its limit `λ → 0` (footnote 8, p. 15), which is the printed MHR form,
asserted as the second clause; the third clause is the printed `λ = 1` form. At `λ = 1`, Lean's
`0 ^ 0 = 1` and `0 ^ 1 = 0` are the paper's values. `F_(λ-Reg) = lambdaRegClass λ`. -/
theorem theorem_4_2 (α Γ : ℝ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1,
      HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α * n⌉₊ n (lambdaRegClass lam) Γ)
        (max (α * (lam * Γ / α * (1 - lam) ^ ((1 - lam) / lam) + 1) ^ (1 / lam) - 1) 0 *
          if (1 - lam) ^ (1 / lam) ≤ α then 1 else 0)) ∧
    HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α * n⌉₊ n (lambdaRegClass 0) Γ)
        (max (α * Real.exp (Γ / (Real.exp 1 * α)) - 1) 0 *
          if 1 / Real.exp 1 ≤ α then 1 else 0) ∧
    HasAsymptoticCC (fun n : ℕ => compComplexity ⌈α * n⌉₊ n (lambdaRegClass 1) Γ)
        (max (Γ + α - 1) 0) := by sorry

end BKMultiUnit
