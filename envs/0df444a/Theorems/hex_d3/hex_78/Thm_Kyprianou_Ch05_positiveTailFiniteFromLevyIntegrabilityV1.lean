-- Prove2me | Theorems.hex_d3.hex_78.Thm_Kyprianou_Ch05_positiveTailFiniteFromLevyIntegrabilityV1
-- name    : Kyprianou.Ch05.positiveTailFiniteFromLevyIntegrabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:02:58.927397+00:00
-- url     : https://prove2.me/theorems/d378a528-1ea2-4d88-a293-af90c92a3c3f
-- title:
--   Positive tails of a Levy measure are finite
-- statement:
--   Positive tails of a Levy measure are finite
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.positiveTailFiniteFromLevyIntegrabilityV1 (Pi : Measure Real)
    (h : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (r : Real) (hr : 0 < r) : Pi (Ioi r) < ⊤ := by sorry
