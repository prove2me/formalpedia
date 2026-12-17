-- Prove2me | Theorems.hex_9f.hex_d7.Thm_BKMultiUnit_proposition_5_1
-- name    : BKMultiUnit.proposition_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:28:24.344594+00:00
-- url     : https://prove2.me/theorems/9fd79cf7-fd4e-5634-a019-7bc818ef9b8e
-- title:
--   Proposition 5.1 — CC^SL over λ-regular distributions equals CC^SL over F*_(λ) (corrected: atom-tolerant class)
-- statement:
--   **Proposition 5.1 (Worst-case distribution characterization).** For any $\lambda\in[0,1]$, $m,n\in\mathbb N$ with $m\le n$, and $\Gamma\in(0,1]$, the competition complexity of the Supply-Limiting VCG Auction in the $m$-unit, $n$-buyer market satisfies
--   $$\mathrm{CC}^{SL}(m,n,\mathcal F_{(\lambda\text{-Reg})},\Gamma)=\mathrm{CC}^{SL}(m,n,\mathcal F^*_{(\lambda)},\Gamma),$$
--   as an equality in $\mathbb N\cup\{\infty\}$.
--
--   Differences from the source:
--   - correction: λ-regular / MHR distributions are defined for distributions with a density f (PDF p. 8: "We assume that F has a probability density function"), via λ·v − (1−F(v))/f(v) non-decreasing (p. 9) → lambdaRegClass λ: probability measures on [0,∞) with v ↦ S(v)^{−λ} (resp. −log S(v) at λ = 0) convex on {v ≥ 0 : S(v) > 0}, S(v) = Pr[x ≥ v] (published SinglePointPricing.Det.IsAlphaSR (1−λ)), plus a monopoly price in the support; no density required, so an atom at the top of the support is allowed; reason: the paper's own worst-case distributions F_(0,r), F_(λ,r) (Definitions 3.1, 4.1) have an atom of mass 1/r at r and are asserted to lie in F_MHR / F_(λ-Reg) (PDF pp. 12, 15); with the density requirement F_TEXP ⊄ F_MHR and the worst-case reduction compares against a class that does not contain its own extremal distributions. For distributions with a density the two conditions coincide ((S^{−λ})'' = λS^{−λ}(h' + λh²), h = f/S); the class only adds distributions with a top atom. Excluded cases: none of the paper's distributions
--   - reading: m, n ∈ ℕ with m ≤ n → any natural numbers m ≤ n, including m = 0 (no supply s ∈ [0]; both sides ∞); reason: the paper does not say whether ℕ contains 0; the m = 0 instance is degenerate and true
--   - encoding: RevOPT_{m:n}(F): revenue of the Bayesian-Optimal Mechanism with a (unspecified) monopoly reserve r* (Lemma 2.1) → revOPT m n μ = supremum over all monopoly reserves r of the mechanism's revenue revOPTWith m n μ r; reason: for the paper's distributions every monopoly reserve gives the same optimal revenue, so the supremum is that common value
--   - encoding: CC = min{k ∈ ℕ : …}, ∞ if no k works; revenues are expectations → compComplexity / ccSL in ℕ∞ (infimum over k ∈ ℕ, ⊤ when empty); revenues are ℝ≥0∞ lower integrals over the product law μ^N, Γ enters as ENNReal.ofReal Γ; reason: Lean convention for the paper's min-or-∞ and for non-negative expectations; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Proposition 5.1, p. 26

import Mathlib
import Definitions.hex_1f.hex_bc.Def_BKMultiUnit_ccSL
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_68.hex_b0.Def_BKMultiUnit_worstClass

open MeasureTheory

namespace BKMultiUnit

/-- **Proposition 5.1** (Worst-case distribution characterization; Babaioff, Feng and Luo,
arXiv:2602.11959v1, Proposition 5.1, p. 26 (PDF p. 26)). For any `λ ∈ [0, 1]`, `m, n ∈ ℕ` with
`m ≤ n`, and `Γ ∈ (0, 1]`, the competition complexity of the Supply-Limiting VCG Auction satisfies
`CC^SL(m, n, F_(λ-Reg), Γ) = CC^SL(m, n, F*_(λ), Γ)`.

Formalization Note. An equality in `ℕ∞`; `F_(λ-Reg) = lambdaRegClass λ`, `F*_(λ) = worstClass λ`.
No lower bound on `m` is imposed (at `m = 0` no supply exists and both sides are `∞`). -/
theorem proposition_5_1 (lam : ℝ) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (m n : ℕ) (hmn : m ≤ n)
    (Γ : ℝ) (hΓ : Γ ∈ Set.Ioc (0 : ℝ) 1) :
    ccSL m n (lambdaRegClass lam) Γ = ccSL m n (worstClass lam) Γ := by sorry

end BKMultiUnit
