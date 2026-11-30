-- Prove2me | Theorems.hex_5f.hex_fc.Thm_MeasureTheory_hittingAfter_eq_debut
-- name    : MeasureTheory.hittingAfter_eq_debut
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:59:13.291714+00:00
-- url     : https://prove2.me/theorems/5ffc2cce-6c81-5fa7-a199-5aecd1906374
-- title:
--   Measure Theory: hitting After eq debut
-- statement:
--   The source theorem `MeasureTheory.hittingAfter_eq_debut` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L73-L75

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

theorem MeasureTheory.hittingAfter_eq_debut [Preorder ι] [InfSet ι] {β : Type*} (u : ι → Ω → β)
    (s : Set β) (n : ι) :
    hittingAfter u s n = debut {p : ι × Ω | u p.1 p.2 ∈ s} n := by sorry
