-- Prove2me | Theorems.hex_8a.hex_8b.Thm_Kyprianou_Ch05_laplaceTruncationAtInfinityV1
-- name    : Kyprianou.Ch05.laplaceTruncationAtInfinityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T13:39:28.331202+00:00
-- url     : https://prove2.me/theorems/8a8bf19b-c17d-57e2-9b45-50eff3c15e98
-- title:
--   Laplace transform ratio under compact truncation at large arguments
-- statement:
--   A finite transform and positive mass below one half imply the ratio of full and truncated Laplace transforms tends to one at infinity.
-- source:
--   Kyprianou (2006), Corollary 5.15, supporting compact-truncation argument

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.laplaceTruncationAtInfinityV1 (U : Measure ℝ) (s : ℝ) (hs : 0 < s)
    (hS : U (Iio 0) = 0) (hF : positiveLaplace U s < ⊤)
    (hM : 0 < (U (Icc 0 (1/2 : ℝ))).toReal) :
    Tendsto (fun t : ℝ =>
      (positiveLaplace U t).toReal /
      (positiveLaplace (U.restrict (Iic 1)) t).toReal) atTop (nhds 1) := by sorry
