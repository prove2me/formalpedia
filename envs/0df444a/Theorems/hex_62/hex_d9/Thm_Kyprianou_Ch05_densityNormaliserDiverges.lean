-- Prove2me | Theorems.hex_62.hex_d9.Thm_Kyprianou_Ch05_densityNormaliserDiverges
-- name    : Kyprianou.Ch05.densityNormaliserDiverges
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:19.140314+00:00
-- url     : https://prove2.me/theorems/62d904a2-10df-5498-8693-e328f8925ff2
-- title:
--   Positive power lower bound implies divergence
-- statement:
--   Positive power lower bound implies divergence
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.densityNormaliserDiverges
    (u : Real → Real) (c p : Real) (hc : 0 < c) (hp : 0 < p)
    (hLower : ∀ᶠ x : Real in atTop, c*x^p ≤ x*u x) :
    Tendsto (fun x : Real => x*u x) atTop atTop := by sorry
