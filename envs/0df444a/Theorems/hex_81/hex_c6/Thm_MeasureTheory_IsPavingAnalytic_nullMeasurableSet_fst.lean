-- Prove2me | Theorems.hex_81.hex_c6.Thm_MeasureTheory_IsPavingAnalytic_nullMeasurableSet_fst
-- name    : MeasureTheory.IsPavingAnalytic.nullMeasurableSet_fst
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:41:45.858266+00:00
-- url     : https://prove2.me/theorems/81c6eaaa-42c0-4fe4-ac7a-de13266c01ec
-- title:
--   Measure Theory Is Paving Analytic: null Measurable Set fst
-- statement:
--   The source theorem `MeasureTheory.IsPavingAnalytic.nullMeasurableSet_fst` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L289-L299

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_ff.hex_bb.Def_BrownianMotion_Choquet_Capacity_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Choquet capacities and the capacitability theorem

A capacity for a paving `p` is a monotone set function `m : Set 𝓧 → ℝ≥0∞` that is continuous along
increasing sequences of sets, and along decreasing sequences of sets of `p`. A set `s` is
capacitable if `m s` is the supremum of `m t` over the sets `t ⊆ s` that are countable intersections
of sets of `p`.

## Main definitions

* `MeasureTheory.Capacity p`: capacities for the paving `p`.
* `MeasureTheory.Measure.capacity`: the capacity defined by a finite measure.
* `MeasureTheory.Capacity.compFst`: the composition of a capacity with the projection `Prod.fst`.
* `MeasureTheory.IsCapacitable m s`: the set `s` is capacitable for the capacity `m`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.isCapacitable`: **Choquet's capacitability theorem**. If the
  paving `p` contains `∅` and is closed under binary unions and intersections, then every analytic
  set for `p` is capacitable for every capacity for `p`.
* `MeasureTheory.IsPavingAnalytic.nullMeasurableSet`: a set that is analytic for the paving of
  measurable sets is null-measurable for every s-finite measure.
* `MeasurableSet.nullMeasurableSet_fst`: **measurable projection theorem**. The projection of a
  measurable set of `𝓧 × 𝓨`, with `𝓨` a standard Borel space, is null-measurable for every
  s-finite measure on `𝓧`.

## References

* [K. Bichteler, *Stochastic integration with jumps*][bichteler2002stochastic]
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/


open Filter
open scoped ENNReal NNReal Topology

variable {𝓧 𝓚 : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)}
  {s t : Set 𝓧} {f : ℕ → Set 𝓧}

open MeasureTheory

variable {m : Capacity p}

namespace Capacity

end Capacity

theorem MeasureTheory.IsPavingAnalytic.nullMeasurableSet_fst {ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι] [CompactIccSpace ι]
    {mι : MeasurableSpace ι} [BorelSpace ι]
    {m𝓧 : MeasurableSpace 𝓧} {s : Set (𝓧 × ι)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure 𝓧) [SFinite μ] :
    NullMeasurableSet (Prod.fst '' s) μ := by sorry
