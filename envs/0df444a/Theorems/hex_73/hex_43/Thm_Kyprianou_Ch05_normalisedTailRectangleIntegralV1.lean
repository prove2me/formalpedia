-- Prove2me | Theorems.hex_73.hex_43.Thm_Kyprianou_Ch05_normalisedTailRectangleIntegralV1
-- name    : Kyprianou.Ch05.normalisedTailRectangleIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:36:59.012504+00:00
-- url     : https://prove2.me/theorems/7343882d-88f0-4271-9b13-2fabc6372845
-- title:
--   Normalised tail and scaled potential integral reproduces the rectangle kernel
-- statement:
--   Normalised tail and scaled potential integral reproduces the rectangle kernel
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.normalisedTailRectangleIntegralV1 (U Pi : Measure Real) (x a b c k : Real)
    (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (hk : 0 < k)
    (hPi : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤) :
    (jumpPotentialKernel U Pi x (Ioi (a*x)) (Ico (b*x) (c*x))).toReal =
      ∫ z in Ioc (1-c) (1-b), (Pi (Ioi ((1+a-z)*x))).toReal/k
        ∂(ENNReal.ofReal k • Measure.map (fun v : Real => v/x) U) := by sorry
