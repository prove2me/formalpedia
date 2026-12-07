-- Prove2me | Theorems.hex_d1.hex_77.Thm_Kyprianou_Ch10_LampertiRepair_canonical_reverse_mass_path_measurable
-- name    : Kyprianou.Ch10.LampertiRepair.canonical_reverse_mass_path_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:55:45.128167+00:00
-- url     : https://prove2.me/theorems/d1774ed6-df4d-502a-8a59-5bc552437d16
-- title:
--   The reverse occupation-clock map has a measurable version on right-continuous mass paths
-- statement:
--   Use countable right dyadic evaluations to get a jointly measurable canonical path, its strict inverse and the encoded reverse coordinate.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.canonical_reverse_mass_path_measurable :
    ∃ R : (Time → Mass) → Time → ℝ × ℝ, Measurable R ∧
      ∀ p : Time → Mass, (∀ t, ContinuousWithinAt p (Ici t) t) → ∀ t : Time,
        let φ := Clock.inverse (Clock.occupation (fun s (_ : Unit) => p s) ()) (t : Mass)
        R p t = encodeKilled (if φ = ⊤ then none else
          if p φ.toNNReal = ⊤ then none else some (p φ.toNNReal).toReal) := by sorry
