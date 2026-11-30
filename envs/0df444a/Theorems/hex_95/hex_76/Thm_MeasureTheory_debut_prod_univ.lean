-- Prove2me | Theorems.hex_95.hex_76.Thm_MeasureTheory_debut_prod_univ
-- name    : MeasureTheory.debut_prod_univ
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:59:06.473638+00:00
-- url     : https://prove2.me/theorems/95763a50-dc5e-4894-9776-5401b8a75043
-- title:
--   Measure Theory: debut prod univ
-- statement:
--   The source theorem `MeasureTheory.debut_prod_univ` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L103-L106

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

theorem MeasureTheory.debut_prod_univ [Preorder ι] [InfSet ι] (n : ι) (I : Set ι)
    [Decidable (Set.Ici n ∩ I).Nonempty] :
    debut (I ×ˢ (.univ : Set Ω)) n = fun _ ↦ if (Set.Ici n ∩ I).Nonempty then
      ((sInf (.Ici n ∩ I) : ι) : WithTop ι) else ⊤ := by sorry
