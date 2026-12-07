-- Prove2me | Theorems.hex_b1.hex_55.Thm_DynStrings_Supplement_adaptive_retry_count_tail
-- name    : DynStrings.Supplement.adaptive_retry_count_tail
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-07T18:29:41.056989+00:00
-- url     : https://prove2.me/theorems/b155a5df-6de8-5cf6-984d-a4572a0bb12c
-- title:
--   Binomial tail bound for adaptive retries
-- statement:
--   Consider a sequence of failure events on a probability space. Assume that a specified failure has conditional mass at most q given any prescribed set of earlier failures, in the form of an intersection-measure inequality. Among the first T trials, the probability of at least r failures is at most the binomial coefficient choose(T,r) multiplied by q to the power r. This formulation allows adaptive trials and includes conditioning events of probability zero.
-- source:
--   A supporting probability lemma for time bounds in Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open MeasureTheory
open scoped ENNReal

theorem DynStrings.Supplement.adaptive_retry_count_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bad : ℕ → Set Ω) (decides : ∀ i, DecidablePred (· ∈ bad i)) (q : ENNReal)
    (conditional : ∀ i (prior : Finset ℕ), (∀ j ∈ prior, j < i) →
      μ ({ω | ∀ j ∈ prior, ω ∈ bad j} ∩ bad i) ≤ μ {ω | ∀ j ∈ prior, ω ∈ bad j} * q)
    (T r : ℕ) :
    μ {ω | r ≤ ((Finset.range T).filter (fun i => ω ∈ bad i)).card} ≤
      (T.choose r : ENNReal) * q ^ r := by sorry
