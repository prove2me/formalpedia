-- Prove2me | Theorems.hex_5f.hex_44.Thm_Kyprianou_Ch05_leftLimitVersionLiftProductFstV1
-- name    : Kyprianou.Ch05.leftLimitVersionLiftProductFstV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:36:33.8514+00:00
-- url     : https://prove2.me/theorems/5f44d2a0-bc5c-4c05-b013-fe6dc4ef22c2
-- title:
--   leftLimitVersionLiftProductFstV1
-- statement:
--   The left-limit property holds on a probability-one event and transfers along the measure-preserving product projection.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), independent killing

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.leftLimitVersionLiftProductFstV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Y Yleft : NNReal → Omega → ℝ) (hLeft : IsLeftLimitVersion P Y Yleft) :
    IsLeftLimitVersion (P.prod Q)
      (fun t (p : Omega × Lambda) => Y t p.1)
      (fun t (p : Omega × Lambda) => Yleft t p.1) := by sorry
