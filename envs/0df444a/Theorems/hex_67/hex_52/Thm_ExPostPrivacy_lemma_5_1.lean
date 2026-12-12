-- Prove2me | Theorems.hex_67.hex_52.Thm_ExPostPrivacy_lemma_5_1
-- name    : ExPostPrivacy.lemma_5_1
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:06:26.645477+00:00
-- url     : https://prove2.me/theorems/675271a7-7e1f-53de-ae44-2356e2b6cc97
-- title:
--   Lemma 5.1 — Basic composition of ex-post guarantees
-- statement:
--   At any fixed horizon $m$, conditional certificates with realized charges $c_i$ and failure bounds $\delta_i$ give the joint transcript the certificate $(\sum_{i<m} c_i,\sum_{i<m}\delta_i)$.
-- source:
--   Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 5.1, p. 8, strict excess as in Definition 4.1

import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem lemma_5_1 {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (δ : ℕ → ℝ) (m : ℕ) (hd : ∀ i < m, 0 ≤ δ i)
    (hs : ∀ n < m, ∀ h, Certified adj (P.rule n h).law (c.val n h) (δ n)) :
    Certified adj (front P A m) (bill c m) (∑ i ∈ Finset.range m, δ i) := by sorry

end ExPostPrivacy
