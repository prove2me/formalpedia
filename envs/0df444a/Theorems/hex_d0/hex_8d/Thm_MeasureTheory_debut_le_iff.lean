-- Prove2me | Theorems.hex_d0.hex_8d.Thm_MeasureTheory_debut_le_iff
-- name    : MeasureTheory.debut_le_iff
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:55:31.730889+00:00
-- url     : https://prove2.me/theorems/d08d1306-b483-4c90-96a5-f5cb2443daa2
-- title:
--   Measure Theory: debut le iff
-- statement:
--   The source theorem `MeasureTheory.debut_le_iff` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L145-L146

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001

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





variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

theorem MeasureTheory.debut_le_iff [WellFoundedLT ι] : debut E n ω ≤ t ↔ ∃ j ∈ Set.Icc n t, (j, ω) ∈ E := by sorry
