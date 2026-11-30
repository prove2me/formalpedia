-- Prove2me | Theorems.hex_b6.hex_9c.Thm_Kyprianou_Ch05_dynkinLampertiFullOpenSupportV1
-- name    : Kyprianou.Ch05.dynkinLampertiFullOpenSupportV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:37:47.03798+00:00
-- url     : https://prove2.me/theorems/b69ccfd4-bdcd-4d46-bb77-e8a29539210b
-- title:
--   The Dynkin-Lamperti density gives zero mass outside the open passage strip
-- statement:
--   The Dynkin-Lamperti density gives zero mass outside the open passage strip
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.dynkinLampertiFullOpenSupportV1 (alpha : Real) :
    let D := ((volume.restrict (Ioi (0 : Real))).prod
      (volume.restrict (Ioc (0 : Real) 1))).withDensity
      (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))
    D (Ioi (0 : Real) ×ˢ Ioo (0 : Real) 1)ᶜ = 0 := by sorry
