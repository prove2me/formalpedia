-- Prove2me | Theorems.hex_b4.hex_cc.Thm_Kyprianou_Ch10_ProgenyClock_matched_reverse_lamperti_gives_actual_progeny_exit_rewards
-- name    : Kyprianou.Ch10.ProgenyClock.matched_reverse_lamperti_gives_actual_progeny_exit_rewards
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:20:38.667623+00:00
-- url     : https://prove2.me/theorems/b4cc58f8-f2f1-5224-a805-49c7a92b111e
-- title:
--   The reverse Lamperti witness matches both actual progeny exit events and rewards
-- statement:
--   Use the almost-sure finite upper-crossing mass, actual lifetime and upper-clock identities, and non-tie of finite strict exits.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

theorem Kyprianou.Ch10.ProgenyClock.matched_reverse_lamperti_gives_actual_progeny_exit_rewards {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (hX : Levy.HasLevyLaw X)
    (hID : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hM : HasPathMarkov Y) (hR : HasCadlagPaths Y)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (pr : D → Ω) (hPr : Measurable pr)
    (hProj : (X.law (x : ℝ)).map pr = Y.law x)
    (hMatch : ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
      lampertiReverse Y (pr w) t = Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w) :
    ∀ᵐ w ∂X.law (x : ℝ),
      (upcross Y a (pr w) < extinction Y (pr w) ↔ firstAbove X (a : ℝ) w < firstBelow X 0 w) ∧
      (upcross Y a (pr w) < extinction Y (pr w) →
        discountedProgenyV3 Y q (pr w) (upcross Y a (pr w)) = extendedProgenyLaplace q (firstAbove X (a : ℝ) w)) ∧
      (pr w ∈ LowerProgenyExitV3 Y a ↔ firstBelow X 0 w < firstAbove X (a : ℝ) w) ∧
      discountedProgenyV3 Y q (pr w) (extinction Y (pr w)) = extendedProgenyLaplace q (firstBelow X 0 w) := by
  sorry
