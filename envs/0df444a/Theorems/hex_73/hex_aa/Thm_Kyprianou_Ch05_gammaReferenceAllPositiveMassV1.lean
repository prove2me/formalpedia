-- Prove2me | Theorems.hex_73.hex_aa.Thm_Kyprianou_Ch05_gammaReferenceAllPositiveMassV1
-- name    : Kyprianou.Ch05.gammaReferenceAllPositiveMassV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:36:29.455332+00:00
-- url     : https://prove2.me/theorems/73aaff48-b8a8-5020-aaf5-be6c1acbdbc7
-- title:
--   Gamma reference cumulative mass at every positive level
-- statement:
--   Gamma reference cumulative mass at every positive level
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.gammaReferenceAllPositiveMassV1 (rho b : Real) (hrho : 0 < rho) (hb : 0 < b) :
    let R := (volume.restrict (Ioi (0 : Real))).withDensity
      (fun z : Real => ENNReal.ofReal (z^(rho-1)/Real.Gamma rho))
    R (Icc 0 b) < ⊤ ∧ (R (Icc 0 b)).toReal = b^rho/Real.Gamma (1+rho) := by sorry
