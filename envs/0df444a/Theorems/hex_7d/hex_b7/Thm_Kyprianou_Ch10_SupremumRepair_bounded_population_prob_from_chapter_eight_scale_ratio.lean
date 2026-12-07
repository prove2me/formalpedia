-- Prove2me | Theorems.hex_7d.hex_b7.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_from_chapter_eight_scale_ratio
-- name    : Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_chapter_eight_scale_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:48:52.31749+00:00
-- url     : https://prove2.me/theorems/7db7471d-b496-52b4-997f-9aca3179b1b3
-- title:
--   The scale ratio at remote barriers gives the finite supremum probability
-- statement:
--   Use the exact finite formulas along barriers x plus n, the Chapter 8 ratio limit, and monotone exhaustion in the original law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows)

theorem Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_chapter_eight_scale_ratio {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x : Time)
    (W : Time → ℝ) (V : ℝ → ℝ) (r : Time)
    (hmatch : ∀ y : ℝ, 0 ≤ y → V y = W y.toNNReal)
    (hRatio : Tendsto (fun a : ℝ => V (a - (x : ℝ)) / V a)
      atTop (𝓝 (Real.exp (-(r : ℝ) * (x : ℝ)))))
    (hFinite : ∀ n : ℕ,
      (Y.law x {w | populationSup Y w ≤ ((x+n : Time) : Mass)}).toReal =
      W ((x+n : Time)-x) / W (x+n)) :
    Y.law x {w | populationSup Y w < ⊤} =
      Immigration.expNegExtended ((r : Mass) * (x : Mass)) := by
  sorry
