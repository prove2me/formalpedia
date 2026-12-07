-- Prove2me | Theorems.hex_b9.hex_06.Thm_Kyprianou_Ch10_result_10_8_v2
-- name    : Kyprianou.Ch10.result_10_8_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:51:22.334778+00:00
-- url     : https://prove2.me/theorems/b9067d0f-0226-52e1-a22d-a5de081067f7
-- title:
--   Bounded population supremum with a continuous scale and actual absorbed paths
-- statement:
--   Corollary 10.8 for the continuous scale representative and the actual absorbed càdlàg Markov branching population. This preserves the finite-barrier and global bounded-supremum formulas and the non-supercritical classification.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows populationSup)

theorem Kyprianou.Ch10.result_10_8_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      (∀ (x a : Time), 0 < x → x ≤ a →
        ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
        (Y.law x {ω | populationSup Y ω ≤ (a : Mass)}).toReal = W (a - x) / W a) ∧
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T)) := by
  sorry
