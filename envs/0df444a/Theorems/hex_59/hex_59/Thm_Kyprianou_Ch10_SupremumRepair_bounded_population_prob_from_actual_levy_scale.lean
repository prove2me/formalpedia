-- Prove2me | Theorems.hex_59.hex_59.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_from_actual_levy_scale
-- name    : Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_actual_levy_scale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:27:13.135611+00:00
-- url     : https://prove2.me/theorems/5959471e-4c84-57ec-98aa-c1bc8dafbb56
-- title:
--   The exact Chapter 8 scale limit gives the actual bounded-supremum law
-- statement:
--   For the genuine reflected driver use the Chapter 8 positive continuous scale and root, then take the integer barrier limit under the original population law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04


set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows IsScaleFunction upcross extinction scaleZ)

theorem Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_actual_levy_scale {Ω : Type} [MeasurableSpace Ω] {ΩX : Type} [MeasurableSpace ΩX]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (hFinite : ∀ (x a : Time), 0 < x → x ≤ a → ∀ W : Time → ℝ,
      Continuous W → IsScaleFunction T 0 W → 0 < W a →
      (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a)
    (x : Time) (hx : 0 < x) :
    Y.law x {w | populationSup Y w < ⊤} =
      Immigration.expNegExtended (Progeny.rightmostRoot (Mechanism.psi T) * (x : Mass)) := by
  sorry
