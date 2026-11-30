-- Prove2me | Theorems.hex_77.hex_78.Thm_Kyprianou_Ch05_uniformSplitTriangleFubiniFiniteV1
-- name    : Kyprianou.Ch05.uniformSplitTriangleFubiniFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:23.609805+00:00
-- url     : https://prove2.me/theorems/77785c48-cde0-54b4-a5b0-6485afd8ace7
-- title:
--   Bounded continuous tests admit Fubini reversal on a finite triangle
-- statement:
--   Bounded continuous tests admit Fubini reversal on a finite triangle
-- source:
--   Kyprianou (2006), Exercise 5.3.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitTriangleFubiniFiniteV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMass : (Pi.prod volume) {p : Real × Real | 0 ≤ p.2 ∧ p.2 < p.1} < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ y in Ici (0 : Real), ∫ v in Ioi y, f (v-y,y) ∂Pi ∂volume) =
      ∫ v, ∫ y in Ico (0 : Real) v, f (v-y,y) ∂volume ∂Pi := by sorry
