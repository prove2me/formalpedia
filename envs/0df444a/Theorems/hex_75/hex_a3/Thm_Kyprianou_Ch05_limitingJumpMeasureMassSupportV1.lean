-- Prove2me | Theorems.hex_75.hex_a3.Thm_Kyprianou_Ch05_limitingJumpMeasureMassSupportV1
-- name    : Kyprianou.Ch05.limitingJumpMeasureMassSupportV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:41:03.341793+00:00
-- url     : https://prove2.me/theorems/75a3eb17-8f55-5d83-b1a3-c9eac816fe1f
-- title:
--   Mass and support of the limiting jump measure
-- statement:
--   The limiting jump pushforward is supported on the positive quadrant and has total mass equal to the first Levy moment.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.limitingJumpMeasureMassSupportV1
    (Pi : Measure Real) [SigmaFinite Pi] :
    let J := Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2})
    J univ = (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) ∧
    J (Ioi (0 : Real) ×ˢ Ioi (0 : Real))ᶜ = 0 := by sorry
