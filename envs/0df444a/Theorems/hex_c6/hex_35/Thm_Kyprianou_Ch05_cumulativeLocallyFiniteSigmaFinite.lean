-- Prove2me | Theorems.hex_c6.hex_35.Thm_Kyprianou_Ch05_cumulativeLocallyFiniteSigmaFinite
-- name    : Kyprianou.Ch05.cumulativeLocallyFiniteSigmaFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:01.070859+00:00
-- url     : https://prove2.me/theorems/c635bab3-8acb-5369-befc-173951619d90
-- title:
--   Locally finite cumulative mass implies sigma finiteness on nonnegative support
-- statement:
--   Locally finite cumulative mass implies sigma finiteness on nonnegative support
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.cumulativeLocallyFiniteSigmaFinite
    (U : Measure Real) (hs : U (Iio 0) = 0)
    (hf : ∀ x : Real, U (Icc 0 x) < ⊤) : SigmaFinite U := by sorry
