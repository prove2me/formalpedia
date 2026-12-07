-- Prove2me | Theorems.hex_7a.hex_30.Thm_Kyprianou_Ch10_LampertiRepair_conditioned_reverse_law_by_clock_inversion
-- name    : Kyprianou.Ch10.LampertiRepair.conditioned_reverse_law_by_clock_inversion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:20:27.076458+00:00
-- url     : https://prove2.me/theorems/7a30580c-dde5-5f4b-86e5-66164a6e43e1
-- title:
--   The conditioned reverse path law follows by canonical clock inversion
-- statement:
--   Push the forward path-law equality through the measurable reverse clock. Both sides agree almost surely with the actual right-continuous path readouts.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.conditioned_reverse_law_by_clock_inversion {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (QX : Measure Ω) (QY : Measure D)
    (hX : ∀ w, Measurable (fun t => X.path t w))
    (hR : ∀ w t, ContinuousWithinAt (lampertiForward X (fun _ => ⊤) w) (Ici t) t)
    (hPath : Measurable (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)))
    (hXLive : ∀ᵐ w ∂QX, Levy.firstStrictNegative X.path w = ⊤ ∧
      (∀ t : Time, Clock.reciprocal X.path w t ≠ ⊤) ∧
      ∀ t : Time, Clock.inverse (Clock.reciprocal X.path w) (t : Mass) ≠ ⊤)
    (hYR : ∀ᵐ w ∂QY, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hLaw : QX.map (fun w : Ω => fun t : Time =>
      ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
      QY.map (fun w : D => fun t : Time => Y.process t w)) :
    QY.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
      QX.map (fun w : Ω => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w)) := by
  sorry
