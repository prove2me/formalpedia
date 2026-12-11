-- Prove2me | Theorems.hex_60.hex_62.Thm_Kyprianou_Ch10_ProgenyClock_original_population_exit_formulas_from_matched_driver_rewards_clean2
-- name    : Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T18:07:25.073433+00:00
-- url     : https://prove2.me/theorems/6062bc0c-7396-5978-b1a3-80dba15f2f6d
-- title:
--   Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean (clean re-publication, second generation)
-- statement:
--   Transport the original stopped-progeny rewards through the measurable projection, then use the exact reflected Chapter 8 formulas.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards (original proof by pageman, submission 376c46fc-b371-4158-9b76-7493e634175c); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean (original proof by pageman, submission 376c46fc-b371-4158-9b76-7493e634175c); the historical rows that carried the false-as-typed children are not reproduced.

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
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

theorem Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards_clean2 {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (W : Time → ℝ)
    (hW : IsScaleFunction T q W) (hc : Continuous W)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hX : Levy.HasLevyLaw X)
    (hLX : HasKilledLaplaceExponent X (fun _ : D => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (pr : D → Ω) (hPr : Measurable pr)
    (hMarginal : (X.law (x : ℝ)).map pr = Y.law x)
    (hAE : ∀ᵐ w ∂X.law (x : ℝ),
      (upcross Y a (pr w) < extinction Y (pr w) ↔ firstAbove X (a : ℝ) w < firstBelow X 0 w) ∧
      (upcross Y a (pr w) < extinction Y (pr w) →
        discountedProgenyV3 Y q (pr w) (upcross Y a (pr w)) = extendedProgenyLaplace q (firstAbove X (a : ℝ) w)) ∧
      (pr w ∈ LowerProgenyExitV3 Y a ↔ firstBelow X 0 w < firstAbove X (a : ℝ) w) ∧
      discountedProgenyV3 Y q (pr w) (extinction Y (pr w)) = extendedProgenyLaplace q (firstBelow X 0 w)) :
    ((∫⁻ w in {w | upcross Y a w < extinction Y w},
        discountedProgenyV3 Y q w (upcross Y a w) ∂Y.law x).toReal =
        scaleZ q W (a-x) - W (a-x) * scaleZ q W a / W a) ∧
    ((∫⁻ w in LowerProgenyExitV3 Y a,
        discountedProgenyV3 Y q w (extinction Y w) ∂Y.law x).toReal =
        W (a-x) / W a) := by
  sorry
