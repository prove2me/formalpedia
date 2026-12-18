-- Prove2me | Theorems.hex_58.hex_20.Thm_CreativeOwnership_example_9_heavy_tails
-- name    : CreativeOwnership.example_9_heavy_tails
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:28.74603+00:00
-- url     : https://prove2.me/theorems/5820b027-1356-58fb-b945-d100c9360094
-- title:
--   Example 9 (Heavy tails) — Pareto creations: $r_g(C_n)$ does not tend to one
-- statement:
--   Let $d=1$, $g=g_{conv}$, and let $X_1, X_2, \dots$ be i.i.d. Pareto random variables with any scale $x_m>0$ and shape $\alpha>0$ (density $\alpha x_m^\alpha/x^{\alpha+1}$ on $[x_m,\infty)$), $C_n=\{X_1,\dots,X_n\}$. Then (i) almost surely, for every $n\ge2$ with $\mathrm{Vol}(g(C_n))>0$, $r_g(C_n)\le \max\{X_1,\dots,X_{n-1}\}/\max\{X_1,\dots,X_n\}$; (ii) almost surely $r_g(C_n)$ does not converge to $1$.
--
--   Differences from the source:
--   - reading: 'r_g(C_n) remains bounded below one' → almost surely r_g(C_n) does not converge to 1; reason: sup_n r_g(C_n) < 1 is false (between records r_g(C_n) gets arbitrarily close to 1); the paper's own justification is that 'the ratio of successive maxima does not converge to one almost surely'
--   - reading: 'Note that r_g(C_n) ≤ max{X_1..X_{n−1}}/max{X_1..X_n}' → almost surely, for every n ≥ 2 with Vol(g(C_n)) > 0; reason: the bound uses X_i > 0, which Pareto variables satisfy almost surely (not at every sample point of Ω); Vol(g(C_n)) > 0 only excludes the undefined ratio 0/0 (probability zero)
--   - encoding: R^1 = R_+ ⊂ R with Lebesgue measure → carrier ℝ with volume; Pareto law = Mathlib paretoMeasure x_m α; reason: ℝ is R^1; paretoMeasure t r has density r t^r x^{−(r+1)} on [t, ∞)
--   - encoding: p_g(C) := ⋂_{c∈C} g(C∖{c}) (Definition 4, p. 12) → p_g(C) := g(C) ∩ ⋂_{c∈C} g(C∖{c}); reason: the two agree on every nonempty corpus, and this statement only evaluates p_g on nonempty corpora (or only at n = 0, which does not affect a limit)
--   - encoding: r_g(C) = Vol(p_g(C))/Vol(g(C)) with Vol Lebesgue measure → permissibleRatio in ℝ≥0∞ with volume (outer Lebesgue measure); reason: the value is the paper's whenever the paper's ratio is defined (0 < Vol(g(C)) < ∞); no measurability side condition is needed for an outer measure
--   - encoding: X_1, X_2, … and C_n = {X_1, …, X_n} → X 0, X 1, … and corpus X n ω = {X 0 ω, …, X (n−1) ω}; reason: re-indexing from 0; every index in the statement is shifted accordingly, so no instance changes
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Example 9 (Heavy tails), p. 23 (PDF 23); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_ab.hex_b4.Def_CreativeOwnership_Asymp_Ratio

open MeasureTheory ProbabilityTheory Filter Topology

namespace CreativeOwnership

/-- Example 9 (Heavy tails; arXiv:2602.12270v1, p. 23). Let `d = 1` (creations are reals, `Vol` is
Lebesgue measure on `ℝ`) and `g = g_conv`. Let `X 0, X 1, …` (the paper's `X_1, X_2, …`) be i.i.d.
Pareto random variables with arbitrary scale `x_m > 0` and shape `α > 0` (density
`α x_m^α / x^{α+1}` on `[x_m, ∞)`), and `C_n = {X_1, …, X_n}`. Then (i) almost surely, for every
`n ≥ 2` with `Vol(g(C_n)) > 0`, `r_g(C_n) ≤ max{X_1, …, X_{n-1}} / max{X_1, …, X_n}`; and
(ii) almost surely `r_g(C_n)` does not converge to `1`. -/
theorem example_9_heavy_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hmeas : ∀ i, Measurable (X i))
    (hind : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (xm α : ℝ) (hxm : 0 < xm) (hα : 0 < α) (hlaw : P.map (X 0) = paretoMeasure xm α) :
    (∀ᵐ ω ∂P, ∀ n : ℕ, 2 ≤ n → 0 < volume (gConv ℝ (corpus X n ω)) →
      permissibleRatio (gConv ℝ) (corpus X n ω) ≤
        ENNReal.ofReal ((⨆ i : Fin (n - 1), X i ω) / (⨆ i : Fin n, X i ω))) ∧
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n : ℕ => permissibleRatio (gConv ℝ) (corpus X n ω)) atTop (𝓝 1) := by sorry

end CreativeOwnership
