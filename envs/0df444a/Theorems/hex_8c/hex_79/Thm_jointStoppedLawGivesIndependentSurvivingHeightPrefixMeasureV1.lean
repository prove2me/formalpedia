-- Prove2me | Theorems.hex_8c.hex_79.Thm_jointStoppedLawGivesIndependentSurvivingHeightPrefixMeasureV1
-- name    : jointStoppedLawGivesIndependentSurvivingHeightPrefixMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:08:30.073838+00:00
-- url     : https://prove2.me/theorems/8c7974f8-7b97-5165-accb-86bfad11624b
-- title:
--   Equal stopped path laws transport the surviving height prefix
-- statement:
--   If the joint law of a lifetime and a stopped path agrees with that of a model killed at a lifetime independent of its unstopped path, the law of the height prefix on survival to T equals the model prefix law multiplied by the probability of that survival. The prefix is kept constant after T to obtain a measurable whole-path test.
-- source:
--   Kyprianou (2006), Exercise 7.1(i), moments of the surviving ladder height

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem jointStoppedLawGivesIndependentSurvivingHeightPrefixMeasureV1
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (D : Ω → WithTop NNReal) (E : Γ → WithTop NNReal)
    (A : Ω → NNReal → WithTop NNReal × WithTop NNReal)
    (Z : NNReal → Γ → NNReal × NNReal)
    (hD : Measurable D) (hA : Measurable A) (hE : Measurable E)
    (hZ : ∀ t, Measurable (Z t))
    (hInd : IndepFun E (fun w t => Z t w) Q)
    (hLaw : let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
          if (s:WithTop NNReal) < E w then (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
          else (⊤,⊤)
      P.map (fun w => (D w,A w)) = Q.map (fun w => (E w,B w)))
    (T : NNReal) :
    (P.restrict (D ⁻¹' Ioi (T:WithTop NNReal))).map
      (fun w t => (((A w (min t T)).2.untopD 0 : NNReal):ℝ)) =
        Q (E ⁻¹' Ioi (T:WithTop NNReal)) •
          Q.map (fun w t => ((Z (min t T) w).2:ℝ)) := by sorry
