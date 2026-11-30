-- Prove2me | Theorems.hex_8a.hex_90.Thm_Kyprianou_Ch05_cumulativeFiniteFromInfinityAsymptotic
-- name    : Kyprianou.Ch05.cumulativeFiniteFromInfinityAsymptotic
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:44:05.031196+00:00
-- url     : https://prove2.me/theorems/8a90702b-ec70-4851-a2a3-94042f3bb3db
-- title:
--   Positive cumulative asymptotic at infinity forces local finiteness
-- statement:
--   Positive cumulative asymptotic at infinity forces local finiteness
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.cumulativeFiniteFromInfinityAsymptotic
    (U : Measure Real) (D : Real → Real)
    (hD : ∀ x : Real, 0 < x → 0 < D x)
    (h : Tendsto (fun x => (U (Icc 0 x)).toReal/D x) atTop (nhds 1)) :
    ∀ b : Real, U (Icc 0 b) < ⊤ := by sorry
