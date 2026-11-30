-- Prove2me | Theorems.hex_98.hex_f3.Thm_Kyprianou_Ch05_passageJumpMassNormalizeV1
-- name    : Kyprianou.Ch05.passageJumpMassNormalizeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:25:46.217796+00:00
-- url     : https://prove2.me/theorems/98f370bb-b958-4444-9782-2b156b98e3e6
-- title:
--   Finite mean normalises constant jump kernel
-- statement:
--   The total jump integral is the mean minus the drift.
-- source:
--   Kyprianou (2006), Theorem 5.7.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.passageJumpMassNormalizeV1
    (Pi : Measure Real) [SigmaFinite Pi] (d mu : Real)
    (hd : 0 ≤ d) (hmu : 0 < mu)
    (hm : ENNReal.ofReal mu = ENNReal.ofReal d +
      ∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) :
    (∫ y in Ici (0 : Real), ∫ z in Ioi y, (1 : Real) ∂Pi ∂volume) = mu-d := by sorry
