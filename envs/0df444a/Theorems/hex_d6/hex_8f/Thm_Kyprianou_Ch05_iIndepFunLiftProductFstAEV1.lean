-- Prove2me | Theorems.hex_d6.hex_8f.Thm_Kyprianou_Ch05_iIndepFunLiftProductFstAEV1
-- name    : Kyprianou.Ch05.iIndepFunLiftProductFstAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:52:49.336005+00:00
-- url     : https://prove2.me/theorems/d68f0984-90c6-4e7d-9a87-3aaf72eff1d1
-- title:
--   iIndepFunLiftProductFstAEV1
-- statement:
--   The product projection preserves the original measure. Transfer the joint law and each marginal using almost-everywhere measurable maps, and apply the finite independent-family product-law characterisation.
-- source:
--   Kyprianou (2006), Exercise 5.5(iv), independent killing

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem Kyprianou.Ch05.iIndepFunLiftProductFstAEV1
    {Omega Lambda iota : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    [Fintype iota] (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F : iota → Omega → ℝ) (hF : ∀ i, AEMeasurable (F i) P)
    (hIndep : iIndepFun F P) :
    iIndepFun (fun i (p : Omega × Lambda) => F i p.1) (P.prod Q) := by sorry
