-- Prove2me | Theorems.hex_7c.hex_63.Thm_BKMultiUnit_lemma_4_5
-- name    : BKMultiUnit.lemma_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:24:13.164134+00:00
-- url     : https://prove2.me/theorems/7c63f404-edfe-5348-a5f9-e1a3eb700f64
-- title:
--   Lemma 4.5 — first-order stochastic dominance holds iff the revenue curves are pointwise ordered
-- statement:
--   **Lemma 4.5 (Revenue curve dominance).** Let $F_1,F_2$ be valuation distributions with revenue curves $R_1,R_2$. Then $F_1$ is first-order stochastically dominated by $F_2$, i.e. $F_1(v)\ge F_2(v)$ for every $v\in\mathbb R$ (with $F(v)=\Pr[x<v]$), if and only if $R_1(q)\le R_2(q)$ for every $q\in[0,1]$.
--
--   Differences from the source:
--   - generalization: valuation distributions of the standing model (density, a monopoly price in the support) → any two probability measures on [0,∞); reason: the proof only compares quantiles F^{-1}(1−q) and uses no density or monopoly price; the paper's distributions are a special case
--   - encoding: R : [0,1] → ℝ₊ with R(0) = lim_{q→0+} R(q) → revenueCurve, ℝ≥0∞-valued, R(0) = limsup_{q→0+} R(q); reason: R(0) is defined for every distribution and equals the paper's limit when it exists; the order on [0,∞] extends the real order
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma 4.5, p. 20

import Mathlib
import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
import Definitions.hex_10.hex_4a.Def_BKMultiUnit_revenueCurve

open MeasureTheory

namespace BKMultiUnit

/-- **Lemma 4.5** (Revenue curve dominance; Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma 4.5,
p. 20 (PDF p. 20)). Let `F₁`, `F₂` be valuation distributions with revenue curves `R₁`, `R₂`. Then
`F₁` is first-order stochastically dominated by `F₂`, i.e. `F₁(v) ≥ F₂(v)` for every `v ∈ ℝ`, if and
only if `R₁(q) ≤ R₂(q)` for every `q ∈ [0, 1]`.

Formalization Note. `F(v) = Pr[x < v]` (`cdfLeft`); revenue curves are `ℝ≥0∞`-valued with
`R(0) = limsup_{q→0+} R(q)` (`revenueCurve`). Stated for every pair of valuation distributions
(probability measures on `[0, ∞)`), with no density or monopoly-price assumption. -/
theorem lemma_4_5 (μ₁ μ₂ : Measure ℝ) (h₁ : IsValueDist μ₁) (h₂ : IsValueDist μ₂) :
    (∀ v : ℝ, cdfLeft μ₂ v ≤ cdfLeft μ₁ v) ↔
      ∀ q ∈ Set.Icc (0 : ℝ) 1, revenueCurve μ₁ q ≤ revenueCurve μ₂ q := by sorry

end BKMultiUnit
