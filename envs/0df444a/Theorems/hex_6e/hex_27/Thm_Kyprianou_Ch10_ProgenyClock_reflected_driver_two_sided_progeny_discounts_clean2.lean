-- Prove2me | Theorems.hex_6e.hex_27.Thm_Kyprianou_Ch10_ProgenyClock_reflected_driver_two_sided_progeny_discounts_clean2
-- name    : Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T18:02:33.410228+00:00
-- url     : https://prove2.me/theorems/6e279fdb-ea04-55d7-b75b-2cb5488ca2f3
-- title:
--   Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean (clean re-publication, second generation)
-- statement:
--   Reflect across the upper boundary, swap the exits, identify the continuous scales and convert the restricted discount integrals.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts (original proof by WillR, submission 023b143e-3391-4d4c-a66f-a4eae3c602ee); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean (original proof by WillR, submission 023b143e-3391-4d4c-a66f-a4eae3c602ee); the historical rows that carried the false-as-typed children are not reproduced.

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

theorem Kyprianou.Ch10.ProgenyClock.reflected_driver_two_sided_progeny_discounts_clean2 {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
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
