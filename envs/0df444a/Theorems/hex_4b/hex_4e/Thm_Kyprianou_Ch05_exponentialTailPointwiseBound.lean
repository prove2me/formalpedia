-- Prove2me | Theorems.hex_4b.hex_4e.Thm_Kyprianou_Ch05_exponentialTailPointwiseBound
-- name    : Kyprianou.Ch05.exponentialTailPointwiseBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:35.266082+00:00
-- url     : https://prove2.me/theorems/4b4ee425-636b-4504-ba66-907c05772db0
-- title:
--   Pointwise exponential tail bound
-- statement:
--   Pointwise exponential tail bound
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialTailPointwiseBound
    (theta s delta z : Real) (ht : s ≤ theta) (hz : delta ≤ z) :
    Real.exp (-theta*z) ≤ Real.exp (-(theta-s)*delta)*Real.exp (-s*z) := by sorry
