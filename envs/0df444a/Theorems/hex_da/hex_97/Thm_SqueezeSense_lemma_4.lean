-- Prove2me | Theorems.hex_da.hex_97.Thm_SqueezeSense_lemma_4
-- name    : SqueezeSense.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:48.376003+00:00
-- url     : https://prove2.me/theorems/da97bd66-511a-54fb-a82a-65a3dee669eb
-- title:
--   Lemma 4 — the law of a sum of independent random vectors is the convolution
-- statement:
--   Let $X$ and $Y$ be independent random vectors in $\mathbb R^n$ with densities $p$ and $q$. Then $X+Y$ has density
--   $$(p*q)(r)=\int_{\mathbb R^n}p(r-r')\,q(r')\,\mathrm dr'\qquad\text{(C1), (C3)}.$$
--   This is the elementary fact behind every Gaussian reduction of Appendix C.
--
--   Differences from the source:
--   - encoding: probability densities p, q : ℝⁿ → ℝ → measurable densities ℝⁿ → ℝ≥0∞ with respect to Lebesgue measure; the law of X + Y is the measure with density p ∗ q; reason: densities of probability laws are non-negative measurable functions; same instances
-- source:
--   arXiv:2609.38678v1, Lemma 4, p. 26

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 4 (C1)–(C3): if `X ∼ p` and `Y ∼ q` are independent random vectors in `ℝⁿ` with
densities `p`, `q`, then `X + Y` has density `p ∗ q`, `(p ∗ q)(r) = ∫ p(r - r') q(r') dr'`. -/
theorem lemma_4 {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → (Fin n → ℝ)) (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (p q : (Fin n → ℝ) → ENNReal) (hp : Measurable p) (hq : Measurable q)
    (hXp : P.map X = volume.withDensity p) (hYq : P.map Y = volume.withDensity q) :
    P.map (fun ω => X ω + Y ω) = volume.withDensity (fun r => ∫⁻ r', p (r - r') * q r') := by sorry

end SqueezeSense
