-- Prove2me | Theorems.hex_a7.hex_0a.Thm_AvramDividend_Classical_avram_locmoll_condition_on_initial_event
-- name    : AvramDividend.Classical.avram_locmoll_condition_on_initial_event
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:02:58.421033+00:00
-- url     : https://prove2.me/theorems/a70a7ed3-25de-58e5-8fcf-f15b4484dd7a
-- title:
--   Conditioning a spectrally negative Lévy process on an initial right-continuous filtration event preserves its paths and triplet
-- statement:
--   Conditioning on an event of positive probability in the initial right-continuous filtration preserves the law of every Lévy increment, its independence from the past, and all pathwise properties. Thus the identical process is a spectrally negative Lévy process with the same triplet and standing assumptions under the conditional probability.
-- source:
--   Supporting 6324f4c8-962c-49fb-96eb-2745b8607087; reuse baf51c16-b8db-418a-ac69-e05fccfaa155.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_condition_on_initial_event
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A) (hPA : P A ≠ 0) :
    ∃ Y : SpectrallyNegativeLevy (ProbabilityTheory.cond P A) 𝓕,
      Y.X = X.X ∧ Y.c = X.c ∧ Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.Standing := by sorry
