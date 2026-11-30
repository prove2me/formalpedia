-- Prove2me | Theorems.hex_8d.hex_e0.Thm_MeasureTheory_MeasurableSpace_prod_mono
-- name    : MeasureTheory.MeasurableSpace.prod_mono
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:45:14.61782+00:00
-- url     : https://prove2.me/theorems/8de0d157-ba17-49f1-acc4-df1ce82d9cf5
-- title:
--   Measure Theory Measurable Space: prod mono
-- statement:
--   The source theorem `MeasureTheory.MeasurableSpace.prod_mono` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean#L379-L383

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000

/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

/-!
# The debut of a set

The debut after `n` of a set `E ⊆ ι × Ω` is the random time `ω ↦ inf {t ≥ n | (t, ω) ∈ E}`.

## Main definitions

* `MeasureTheory.debut E n`: the debut of `E` after `n`.
* `MeasureTheory.ProgMeasurableSet E 𝓕`: the set `E` is progressively measurable for the
  filtration `𝓕`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.nullMeasurable_debut`: the debut of an analytic set is
  null-measurable with respect to any s-finite measure.
* `MeasureTheory.isStoppingTime_debut`: **debut theorem**. The debut of a progressively measurable
  set is a stopping time, for a filtration that is right-continuous and complete with respect to an
  s-finite measure.
* `MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter`: the hitting time of a
  measurable set by a progressively measurable process is a stopping time, under the same
  assumptions on the filtration.

## Implementation notes

We follow the implementation of hitting times in `Mathlib.Probability.Process.HittingTime`.
The debut has values in `WithTop ι`, ensuring that it is always well-defined.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

@[gcongr]
theorem MeasureTheory.MeasurableSpace.prod_mono {mι : MeasurableSpace ι} {mι' : MeasurableSpace ι}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω}
    (h₁ : mι ≤ mι') (h₂ : mΩ ≤ mΩ') :
    mι.prod mΩ ≤ mι'.prod mΩ' := by sorry
