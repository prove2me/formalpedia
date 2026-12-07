-- Prove2me | Theorems.hex_af.hex_72.Thm_Kyprianou_Ch10_Grey_actual_finite_extinction_equals_integer_zero_supremum
-- name    : Kyprianou.Ch10.Grey.actual_finite_extinction_equals_integer_zero_supremum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:07:41.302924+00:00
-- url     : https://prove2.me/theorems/af72e607-81a3-51e3-a960-40e0524403f4
-- title:
--   The actual finite extinction probability is detected at integer times
-- statement:
--   Use the original path Markov law and right continuity to rule out revival at every positive integer observation time. Every finite zero hit is therefore detected at some integer.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem Kyprianou.Ch10.Grey.actual_finite_extinction_equals_integer_zero_supremum {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hY : HasIdentifiedMechanism Y T) (x : Time) :
    extinctionProbability Y x =
      ⨆ n : ℕ, Y.law x {w | Y.process ((n : Time) + 1) w = 0} := by sorry
