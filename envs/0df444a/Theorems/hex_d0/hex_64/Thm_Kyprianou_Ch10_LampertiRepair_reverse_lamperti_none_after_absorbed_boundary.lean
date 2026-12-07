-- Prove2me | Theorems.hex_d0.hex_64.Thm_Kyprianou_Ch10_LampertiRepair_reverse_lamperti_none_after_absorbed_boundary
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_lamperti_none_after_absorbed_boundary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:38:25.299487+00:00
-- url     : https://prove2.me/theorems/d0646e8a-666f-55af-b0c1-168807556f72
-- title:
--   Reverse Lamperti is in the cemetery after an absorbed population reaches its clock boundary
-- statement:
--   Extinction makes the occupation clock constant, and explosion makes it infinite immediately after contact. In either case the reverse observation is the cemetery.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_lamperti_none_after_absorbed_boundary {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (b u : Time)
    (h : (∀ s ≥ b, Y.process s w = 0) ∨ (∀ s ≥ b, Y.process s w = ⊤))
    (hu : Clock.occupation Y.process w b ≤ (u : Mass)) :
    lampertiReverse Y w u = none := by sorry
