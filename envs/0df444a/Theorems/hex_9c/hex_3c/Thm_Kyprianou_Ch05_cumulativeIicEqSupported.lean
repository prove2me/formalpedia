-- Prove2me | Theorems.hex_9c.hex_3c.Thm_Kyprianou_Ch05_cumulativeIicEqSupported
-- name    : Kyprianou.Ch05.cumulativeIicEqSupported
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:18.702564+00:00
-- url     : https://prove2.me/theorems/9c3cfd39-b9e1-4ab0-9464-a6b2130cac1a
-- title:
--   Cumulative mass equals the lower half-line mass on nonnegative support
-- statement:
--   Cumulative mass equals the lower half-line mass on nonnegative support
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.cumulativeIicEqSupported
    (U : Measure Real) (hs : U (Iio 0) = 0) (x : Real) :
    U (Iic x) = U (Icc 0 x) := by sorry
