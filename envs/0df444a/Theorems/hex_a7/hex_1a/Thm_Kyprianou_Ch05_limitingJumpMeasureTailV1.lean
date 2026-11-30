-- Prove2me | Theorems.hex_a7.hex_1a.Thm_Kyprianou_Ch05_limitingJumpMeasureTailV1
-- name    : Kyprianou.Ch05.limitingJumpMeasureTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:30:08.723057+00:00
-- url     : https://prove2.me/theorems/a71ac84e-7036-4e4a-9837-3181791fbed2
-- title:
--   Joint tails of the limiting positive passage measure
-- statement:
--   The pushforward of Lebesgue measure times the Levy measure on the positive crossing triangle has joint upper tails given by the shifted Levy tail integral.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.limitingJumpMeasureTailV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Measure.map (fun p : Real × Real => (p.2-p.1,p.1))
      ((volume.prod Pi).restrict {p : Real × Real | 0 < p.1 ∧ p.1 < p.2}))
      (Ioi a ×ˢ Ioi b) =
      ∫⁻ y in Ici (0 : Real), (if b < y then Pi (Ioi (a+y)) else 0) ∂volume := by sorry
