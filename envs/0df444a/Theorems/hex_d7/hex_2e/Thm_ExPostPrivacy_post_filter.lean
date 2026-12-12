-- Prove2me | Theorems.hex_d7.hex_2e.Thm_ExPostPrivacy_post_filter
-- name    : ExPostPrivacy.post_filter
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:06:37.840543+00:00
-- url     : https://prove2.me/theorems/d72ef046-5323-5093-a93e-c1651f9392d3
-- title:
--   Filter for output-dependent charges
-- statement:
--   When each approved ex-post mechanism fits the remaining budget on every output, the censored request and answer transcript satisfies $(E,D)$-DP.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 5.2

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main ZCDPtoGDP.Sharp
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem post_filter {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (b : Rate R Y) (E D : ℝ) (he : 0 < E) (hd : 0 ≤ D) :
    let g : Gate R Y := fun n w => paid c n w < E ∧ quote b n w ≤ D
    (∀ n w, allowed g n w →
      Certified adj ((P.rule n (context n w)).law) (c.val n (context n w)) (b.val n (context n w)) ∧
      ∀ y, paid c n w + c.val n (context n w) y ≤ E) →
    ContinualCounting.IsApproxDP adj (output P A g) E D := by sorry

end ExPostPrivacy
