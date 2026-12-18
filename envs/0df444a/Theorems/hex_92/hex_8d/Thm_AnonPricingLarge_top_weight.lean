-- Prove2me | Theorems.hex_92.hex_8d.Thm_AnonPricingLarge_top_weight
-- name    : AnonPricingLarge.top_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:31.866514+00:00
-- url     : https://prove2.me/theorems/928d871c-24c7-5144-a7d4-3a0ea357ef5e
-- title:
--   Selecting a top quantile with ties
-- statement:
--   For a probability law $F$ on nonnegative values and $p\in[0,1]$, one can choose a measurable selection probability $w(v)\in[0,1]$ of total mass $p$ such that for every threshold $r$,
--   $$\int_{[r,\infty)} w(v)\,dF(v)=\min\{p,\Pr[v\ge r]\}.$$
--   Fractional selection at the cutoff handles an atom without changing the law.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Section 2, quantile thresholds and randomized treatment of atoms. Auxiliary atom-inclusive form.

import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
open AnonPricingLarge MeasureTheory Set

theorem AnonPricingLarge.top_weight (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : IsValueLaw μ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : ∃ w : ℝ → ℝ, Measurable w ∧ (∀ t, 0 ≤ w t ∧ w t ≤ 1) ∧
    (∫ t, w t ∂μ) = p ∧ ∀ r : ℝ, (∫ t in Ici r, w t ∂μ) = min p (μ.real (Ici r)) := by sorry
