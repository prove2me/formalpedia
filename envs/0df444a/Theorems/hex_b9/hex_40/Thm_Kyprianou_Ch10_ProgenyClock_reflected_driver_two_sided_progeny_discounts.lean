-- Prove2me | Theorems.hex_b9.hex_40.Thm_Kyprianou_Ch10_ProgenyClock_reflected_driver_two_sided_progeny_discounts
-- name    : Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:53:30.807628+00:00
-- url     : https://prove2.me/theorems/b940e1ac-408f-5538-ab11-bc1fd5f52ec7
-- title:
--   Both original driver exit discounts follow from reflected Chapter 8
-- statement:
--   Reflect across the upper boundary, swap the exits, identify the continuous scales and convert the restricted discount integrals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a)
    (W : Time → ℝ) (hW : IsScaleFunction T q W) (hc : Continuous W)
    (hU : Measurable (firstAbove X (a : ℝ))) (hN : Measurable (firstBelow X 0)) :
    ((∫⁻ w in {w | firstAbove X (a : ℝ) w < firstBelow X 0 w},
        extendedProgenyLaplace q (firstAbove X (a : ℝ) w) ∂X.law (x : ℝ)).toReal =
      scaleZ q W (a-x) - W (a-x) * scaleZ q W a / W a) ∧
    ((∫⁻ w in {w | firstBelow X 0 w < firstAbove X (a : ℝ) w},
        extendedProgenyLaplace q (firstBelow X 0 w) ∂X.law (x : ℝ)).toReal =
      W (a-x) / W a) := by
  sorry
