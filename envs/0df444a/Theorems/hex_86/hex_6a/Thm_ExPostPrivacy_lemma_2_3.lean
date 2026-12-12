-- Prove2me | Theorems.hex_86.hex_6a.Thm_ExPostPrivacy_lemma_2_3
-- name    : ExPostPrivacy.lemma_2_3
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:04:21.2702+00:00
-- url     : https://prove2.me/theorems/866ac6c3-e031-5a16-afcd-6ffb3d02fd40
-- title:
--   Lemma 2.3 — From differential privacy to approximate concentration
-- statement:
--   For probability laws with two-sided $(\varepsilon,\delta)$-DP, $\varepsilon\ge0$ and $0\le\delta\le1$, each neighboring pair admits good probability laws of weight at least $1-\delta$ with two-sided concentrated cost $\varepsilon^2/2$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.3, forward implication, p. 5

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem lemma_2_3 {X Y : Type} [MeasurableSpace Y] (adj : X → X → Prop)
    (M : X → Measure Y) (hp : ∀ x, IsProbabilityMeasure (M x))
    (ε δ : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : ContinualCounting.IsApproxDP (fun x y => adj x y ∨ adj y x) M ε δ) :
    ∀ x x', adj x x' → Approx (M x) (M x') (ε^2/2) δ := by sorry

end ExPostPrivacy
