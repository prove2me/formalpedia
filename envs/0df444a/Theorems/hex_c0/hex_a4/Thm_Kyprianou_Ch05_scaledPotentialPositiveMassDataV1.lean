-- Prove2me | Theorems.hex_c0.hex_a4.Thm_Kyprianou_Ch05_scaledPotentialPositiveMassDataV1
-- name    : Kyprianou.Ch05.scaledPotentialPositiveMassDataV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:37:01.553073+00:00
-- url     : https://prove2.me/theorems/c0a44ffd-5b1f-488e-a5ab-bffcfda9a0d0
-- title:
--   Normalised potential measures have finite compact masses and the exact scaling formula
-- statement:
--   Normalised potential measures have finite compact masses and the exact scaling formula
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.scaledPotentialPositiveMassDataV1 (U : Measure Real) (k : Real → Real)
    (hfin : ∀ t, 0 < t → positiveLaplace U t < ⊤) :
    let M : Real → Measure Real := fun x => if 0 < x then
      ENNReal.ofReal (k x) • Measure.map (fun z : Real => z/x) U else 0
    (∀ x b : Real, 0 < b → M x (Icc 0 b) < ⊤) ∧
    (∀ x b : Real, 0 < x → 0 ≤ k x → 0 < b →
      (M x (Icc 0 b)).toReal = (U (Icc 0 (b*x))).toReal * k x) := by sorry
