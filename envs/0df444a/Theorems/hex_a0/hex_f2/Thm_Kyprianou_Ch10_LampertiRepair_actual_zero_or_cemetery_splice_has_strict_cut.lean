-- Prove2me | Theorems.hex_a0.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_actual_zero_or_cemetery_splice_has_strict_cut
-- name    : Kyprianou.Ch10.LampertiRepair.actual_zero_or_cemetery_splice_has_strict_cut
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:52:01.619142+00:00
-- url     : https://prove2.me/theorems/a0f2ce8b-52e6-5db8-a7ef-85d0a6ca2375
-- title:
--   The first strict bad mark recovers the actual terminal clock in both endpoint cases
-- statement:
--   At explosion the cemetery is already present. At zero extinction the regular fresh driver enters the strict negative half-line arbitrarily soon, whether or not independently killed by then.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_zero_or_cemetery_splice_has_strict_cut (V : Time → ℝ × ℝ) (L : Mass) (zeroEnd : Bool)
    (X : Time → ℝ) (ζ : Mass)
    (hBefore : ∀ t : Time, (t : Mass) < L → (V t).2 = 0 ∧ 0 ≤ (V t).1)
    (hCemetery : L ≠ ⊤ → zeroEnd = false → V L.toNNReal = (0,1))
    (hZero : L ≠ ⊤ → zeroEnd = true → ∀ t : Time, L < (t : Mass) →
      V t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t - L.toNNReal),0) else (0,1))
    (hReg : zeroEnd = true → X 0 = 0 ∧ Levy.firstStrictNegative (fun t (_ : Unit) => X t) () = 0) :
    sInf {t : Mass | t ≠ ⊤ ∧ ((V t.toNNReal).2 ≠ 0 ∨ (V t.toNNReal).1 < 0)} = L := by sorry
