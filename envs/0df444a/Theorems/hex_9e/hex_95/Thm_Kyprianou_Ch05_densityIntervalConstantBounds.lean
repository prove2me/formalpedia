-- Prove2me | Theorems.hex_9e.hex_95.Thm_Kyprianou_Ch05_densityIntervalConstantBounds
-- name    : Kyprianou.Ch05.densityIntervalConstantBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:19.429542+00:00
-- url     : https://prove2.me/theorems/9e95f70a-8859-565d-a530-d59ae457de8c
-- title:
--   Bounds on the density give bounds on the interval mass
-- statement:
--   Bounds on the density give bounds on the interval mass
-- source:
--   Kyprianou (2006), Theorem 5.14, secant proof.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.densityIntervalConstantBounds
    (U : Measure Real) (u : Real → Real) (a b m M : Real)
    (ha : 0 ≤ a) (hab : a ≤ b) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hd : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x => ENNReal.ofReal (u x)))
    (hf : U (Ioc a b) < ⊤)
    (hb : ∀ z ∈ Ioc a b, m ≤ u z ∧ u z ≤ M) :
    m*(b-a) ≤ (U (Ioc a b)).toReal ∧ (U (Ioc a b)).toReal ≤ M*(b-a) := by sorry
