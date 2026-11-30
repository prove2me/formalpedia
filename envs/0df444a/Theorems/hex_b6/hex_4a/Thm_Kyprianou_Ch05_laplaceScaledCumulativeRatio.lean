-- Prove2me | Theorems.hex_b6.hex_4a.Thm_Kyprianou_Ch05_laplaceScaledCumulativeRatio
-- name    : Kyprianou.Ch05.laplaceScaledCumulativeRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:21:13.483378+00:00
-- url     : https://prove2.me/theorems/b64af9f5-101f-4307-b0c9-13df171bf840
-- title:
--   The normalised scaled cumulative integral equals the normalised Laplace transform
-- statement:
--   The normalised scaled cumulative integral equals the normalised Laplace transform
-- source:
--   Kyprianou (2006), Theorem 5.13, Abelian direction.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.laplaceScaledCumulativeRatio
    (U : Measure Real) (hs : U (Iio 0) = 0)
    (hf : ∀ a : Real, U (Icc 0 a) < ⊤)
    (x : Real) (hx : 0 < x) (hpos : 0 < (U (Icc 0 x)).toReal)
    (hi : IntegrableOn (fun y : Real =>
      Real.exp (-y)*((U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal)) (Ioi 0)) :
    positiveLaplace U (1/x) ≠ ⊤ ∧
    (positiveLaplace U (1/x)).toReal/(U (Icc 0 x)).toReal =
      ∫ y : Real in Ioi 0, Real.exp (-y)*((U (Icc 0 (x*y))).toReal/(U (Icc 0 x)).toReal) := by sorry
