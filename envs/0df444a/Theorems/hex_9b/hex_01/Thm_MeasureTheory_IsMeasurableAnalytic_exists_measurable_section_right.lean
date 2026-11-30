-- Prove2me | Theorems.hex_9b.hex_01.Thm_MeasureTheory_IsMeasurableAnalytic_exists_measurable_section_right
-- name    : MeasureTheory.IsMeasurableAnalytic.exists_measurable_section_right
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:41:47.314578+00:00
-- url     : https://prove2.me/theorems/9b01aecf-c680-48e9-96f8-c8282de70580
-- title:
--   Measure Theory Is Measurable Analytic: exists measurable section right
-- statement:
--   The source theorem `MeasureTheory.IsMeasurableAnalytic.exists_measurable_section_right` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/MeasurableSection.lean#L538-L545

import Definitions.hex_8e.hex_ab.Def_BrownianMotion_Choquet_AnalyticSet_F002
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Measurable section theorems

Let `s` be a subset of `ℝ≥0 × Ω` that is analytic for the paving of measurable sets (for example a
measurable set) and let `μ` be an s-finite measure on `Ω`. We prove that there is a measurable
`τ : Ω → WithTop ℝ≥0` whose graph is contained in `s` where `τ ≠ ⊤`, and such that `τ ω ≠ ⊤` for
`μ`-almost every `ω` in the projection of `s` on `Ω`.

For a subset `s` of `𝓨 × Ω` with `𝓨` a nonempty standard Borel space, we obtain a measurable
`τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of `s`, such that
`(τ ω, ω) ∈ s` for `ω ∈ A`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left_nnreal`: measurable section
  theorem for an analytic subset of `ℝ≥0 × Ω`.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right_nnreal`: the same for an analytic
  subset of `Ω × ℝ≥0`.
* `MeasurableSet.exists_measurable_section_left_nnreal`,
  `MeasurableSet.exists_measurable_section_right_nnreal`: the same for measurable sets.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left`,
  `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right`,
  `MeasurableSet.exists_measurable_section_left`, `MeasurableSet.exists_measurable_section_right`:
  measurable section theorems for subsets of `𝓨 × Ω` and `Ω × 𝓨`, with `𝓨` a nonempty standard
  Borel space.

## Implementation notes

The section is obtained as the infimum of a sequence of measurable sections: at each step, we use
Choquet's capacitability theorem to get a measurable section of the part of `s` above the set where
the previous sections are `⊤`, defined on a set of at least half the measure of the projection of
that part.

For a standard Borel space `𝓨`, we embed `𝓨` in `ℝ≥0` and use the result for `ℝ≥0`. The section
is a function `Ω → 𝓨` together with the measurable set on which it is a section, rather than a
function `Ω → Option 𝓨`, since `Option 𝓨` has no measurable space structure in Mathlib.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}

open MeasureTheory

/-! ### Measurable section theorem for a standard Borel space -/

theorem MeasureTheory.IsMeasurableAnalytic.exists_measurable_section_right {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (Ω × 𝓨)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (ω, τ ω) ∈ s) ∧
      A =ᵐ[μ] Prod.fst '' s := by sorry
