-- Prove2me | Theorems.hex_97.hex_73.Thm_Kyprianou_Ch10_LampertiRepair_forward_population_decoder_on_right_continuous_paths
-- name    : Kyprianou.Ch10.LampertiRepair.forward_population_decoder_on_right_continuous_paths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:54.471644+00:00
-- url     : https://prove2.me/theorems/9773d08d-52b7-5f99-93d9-5a42e1e0763a
-- title:
--   A measurable decoder on right-continuous paths
-- statement:
--   Recover the reciprocal clock, killing and population evaluations on the measurable right-continuous path space.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.forward_population_decoder_on_right_continuous_paths (t : Time) :
    let S := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
    let X (s : Time) (p : ℝ × (S × Mass)) := p.1 - p.2.1.val s
    let kill (p : ℝ × (S × Mass)) := p.2.2
    Measurable (fun p =>
      let θ := Clock.inverse (Clock.reciprocal X p) (t : Mass)
      let τ := Levy.firstStrictNegative X p
      if kill p ≠ ⊤ ∧ kill p ≤ θ then (⊤ : Mass)
      else if τ ≠ ⊤ ∧ τ ≤ θ then 0
      else if θ = ⊤ then ⊤
      else ENNReal.ofReal (X θ.toNNReal p)) := by
  sorry
