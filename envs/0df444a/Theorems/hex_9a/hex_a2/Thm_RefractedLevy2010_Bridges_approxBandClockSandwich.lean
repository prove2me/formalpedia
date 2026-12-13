-- Prove2me | Theorems.hex_9a.hex_a2.Thm_RefractedLevy2010_Bridges_approxBandClockSandwich
-- name    : RefractedLevy2010.Bridges.approxBandClockSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:31.445374+00:00
-- url     : https://prove2.me/theorems/9aa28e2a-fb82-5f55-8918-34bd18688d31
-- title:
--   Uniform path approximation sandwiches both band passage clocks
-- statement:
--   Use upper passage comparison for the original path and for its negative, then take the truncated minimum.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.approxBandClockSandwich {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (K : ℝ≥0) (l a ε : ℝ) (h : ∀ t ≤ K, |V t ω-U t ω| ≤ ε) :
    min (min (lower U (l+ε) ω) (upper U (a-ε) ω)) (K : ℝ≥0∞) ≤
        min (min (lower V l ω) (upper V a ω)) (K : ℝ≥0∞) ∧
    min (min (lower V l ω) (upper V a ω)) (K : ℝ≥0∞) ≤
        min (min (lower U (l-ε) ω) (upper U (a+ε) ω)) (K : ℝ≥0∞)  := by sorry
