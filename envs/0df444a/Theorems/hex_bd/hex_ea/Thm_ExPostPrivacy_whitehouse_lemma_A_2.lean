-- Prove2me | Theorems.hex_bd.hex_ea.Thm_ExPostPrivacy_whitehouse_lemma_A_2
-- name    : ExPostPrivacy.whitehouse_lemma_A_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:57:37.133255+00:00
-- url     : https://prove2.me/theorems/bdea6967-4609-528e-a84a-1c52d4e9d545
-- title:
--   Whitehouse Lemma A.2 — Exact line crossing
-- statement:
--   For standard scalar Brownian motion, the probability of ever reaching the line $at+b$ equals $\exp(-2ab)$ for $a,b>0$.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma A.2, p. 14

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_A_2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ) (β : ℝ) (hb : 0 < β) (hb' : β < 1)
    (a b : ℝ) (ha : 0 < a) (hc : 0 < b) (hab : Real.exp (-(2*a*b)) = β) :
    μ {w | ∃ t : ℝ≥0, a*(t : ℝ) + b ≤ B t w} = ENNReal.ofReal β := by sorry

end ExPostPrivacy
