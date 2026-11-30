-- Prove2me | Theorems.hex_7f.hex_a0.Thm_Kyprianou_Ch05_normalisedCutoffLevyTailIntegrableV1
-- name    : Kyprianou.Ch05.normalisedCutoffLevyTailIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T22:38:29.843135+00:00
-- url     : https://prove2.me/theorems/7fa0b71e-e482-40c7-8d28-435fd56ace84
-- title:
--   Integrability of normalised cutoff Lévy tail
-- statement:
--   The shifted and normalised positive Levy tail is integrable when cut off at a nonnegative level.
-- source:
--   Kyprianou (2006), Theorem 5.7, renewal kernel

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.normalisedCutoffLevyTailIntegrableV1
    (Pi : Measure Real) (a b C : Real) (ha : 0 < a) (hb : 0 ≤ b) (hC : 0 < C)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤)
    (hi : IntegrableOn (fun t : Real => (Pi (Ioi t)).toReal) (Ici 0))
    (g : Real → Real) (hg : Antitone g)
    (heq : ∀ t : Real, 0 ≤ t → g t = (Pi (Ioi (t+a))).toReal / C) :
    Integrable (fun t : Real => if b < t then g t else 0) := by sorry
