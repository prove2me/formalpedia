-- Prove2me | Theorems.hex_8d.hex_92.Thm_Kyprianou_Ch05_exponentialTailIntegralBound
-- name    : Kyprianou.Ch05.exponentialTailIntegralBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:15.997088+00:00
-- url     : https://prove2.me/theorems/8d9260ac-a551-46c3-b5df-5941d566879a
-- title:
--   Laplace tail bounded by transform at a lower rate
-- statement:
--   Laplace tail bounded by transform at a lower rate
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialTailIntegralBound
    (U : Measure Real) (theta s delta : Real) (ht : s ≤ theta) :
    (∫⁻ z in Ioi delta, ENNReal.ofReal (Real.exp (-theta*z)) ∂U) ≤
      ENNReal.ofReal (Real.exp (-(theta-s)*delta))*positiveLaplace U s := by sorry
