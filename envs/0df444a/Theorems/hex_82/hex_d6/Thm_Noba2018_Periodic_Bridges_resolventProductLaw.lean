-- Prove2me | Theorems.hex_82.hex_d6.Thm_Noba2018_Periodic_Bridges_resolventProductLaw
-- name    : Noba2018.Periodic.Bridges.resolventProductLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:31:05.258832+00:00
-- url     : https://prove2.me/theorems/82d642b7-9148-524f-9638-a15f83ac3358
-- title:
--   Resolvent Product Law
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.resolventProductLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r y : ℝ) (hr : 0 < r)
    (U : Measure ℝ) (hU : IsHalflineKilledResolvent P (shifted L.X y) (q+r) U) :
    let Q := P.prod (expMeasure r)
    let E := {w : Ω × ℝ | (w.2.toNNReal : WithTop ℝ≥0) < tauMinus (shifted L.X y) 0 w.1}
    let D := fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))
    (Q.withDensity (E.indicator D)).map (fun w : Ω × ℝ => y+L.X w.2.toNNReal w.1) =
      ENNReal.ofReal r • U := by sorry
