-- Prove2me | Theorems.hex_6f.hex_c1.Thm_independentLifetimeProductPreservesWholeStoppedLawV1
-- name    : independentLifetimeProductPreservesWholeStoppedLawV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:34:38.030434+00:00
-- url     : https://prove2.me/theorems/6fc16d13-7166-5690-91e2-388b04bfbecd
-- title:
--   Equal whole-path laws stay equal under a measurable independent lifetime censor
-- statement:
--   A model path can be replaced by a path of the same law on a different sample space after equipping it with an independent copy of the original lifetime. Every measurable function of path and lifetime retains exactly the same law.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
open Set Filter MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem independentLifetimeProductPreservesWholeStoppedLawV1
    {Ω Γ Path Life W : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace Path] [MeasurableSpace Life] [MeasurableSpace W]
    (P : Measure Ω) (Q : Measure Γ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (x : Ω → Path) (y : Γ → Path) (L : Ω → Life)
    (hx : Measurable x) (hy : Measurable y) (hL : Measurable L)
    (hInd : IndepFun L x P) (hLaw : P.map x = Q.map y)
    (f : Path × Life → W) (hf : Measurable f) :
    P.map (fun w => f (x w,L w)) =
      (Q.prod (P.map L)).map (fun z => f (y z.1,z.2)) := by sorry
