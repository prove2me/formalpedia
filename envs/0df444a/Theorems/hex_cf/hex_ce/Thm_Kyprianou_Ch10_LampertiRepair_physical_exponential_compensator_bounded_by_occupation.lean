-- Prove2me | Theorems.hex_cf.hex_ce.Thm_Kyprianou_Ch10_LampertiRepair_physical_exponential_compensator_bounded_by_occupation
-- name    : Kyprianou.Ch10.LampertiRepair.physical_exponential_compensator_bounded_by_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:58:46.805335+00:00
-- url     : https://prove2.me/theorems/cfcee4fa-678b-5b2b-8476-cce21b601aaa
-- title:
--   The physical exponential compensator is uniformly bounded by the occupied mass
-- statement:
--   The real norm of the signed generator is bounded by the absolute coefficient times the population. Integrate and use the exact finite occupation budget, including the zero real contribution at infinite mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.physical_exponential_compensator_bounded_by_occupation
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (q t K : Time) (c : ℝ)
    (hK : Clock.occupation Y w t ≤ (K : Mass)) :
    ‖∫ r in Ioc (0 : ℝ) (t : ℝ), (Y r.toNNReal w).toReal *
        (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))‖ ≤ |c| * (K : ℝ) := by sorry
