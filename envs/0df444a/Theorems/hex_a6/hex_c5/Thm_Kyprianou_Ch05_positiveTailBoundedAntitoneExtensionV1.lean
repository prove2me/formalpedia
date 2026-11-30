-- Prove2me | Theorems.hex_a6.hex_c5.Thm_Kyprianou_Ch05_positiveTailBoundedAntitoneExtensionV1
-- name    : Kyprianou.Ch05.positiveTailBoundedAntitoneExtensionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:54:08.096958+00:00
-- url     : https://prove2.me/theorems/a6c5ff66-d771-40a5-81f9-16d77082ca5d
-- title:
--   Bounded antitone extension of the positive Levy tail
-- statement:
--   The Levy tail clamped to a positive argument and normalised by a finite constant is antitone and bounded by one.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveTailBoundedAntitoneExtensionV1
    (Pi : Measure Real) (a : Real) (ha : 0 < a)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤) :
    let C : Real := max 1 (Pi (Ioi a)).toReal
    let g : Real → Real := fun t => (Pi (Ioi (max a (t+a)))).toReal / C
    0 < C ∧ Antitone g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧
      (∀ t : Real, 0 ≤ t → g t = (Pi (Ioi (t+a))).toReal / C) := by sorry
