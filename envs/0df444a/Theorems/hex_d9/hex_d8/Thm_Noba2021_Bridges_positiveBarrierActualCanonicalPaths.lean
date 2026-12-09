-- Prove2me | Theorems.hex_d9.hex_d8.Thm_Noba2021_Bridges_positiveBarrierActualCanonicalPaths
-- name    : Noba2021.Bridges.positiveBarrierActualCanonicalPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:48.168491+00:00
-- url     : https://prove2.me/theorems/d9d811b8-cc5f-515e-8c2f-70d1c0078d2d
-- title:
--   Actual positive-barrier paths satisfy the deterministic two-sided Skorokhod fixed point
-- statement:
--   Match the actual Stieltjes regulators to the canonical upper and lower regulators, preserving their mutual singularity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.positiveBarrierActualCanonicalPaths {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a x : ℝ) (ha : 0<a) :
    let π := barrier M a x
    ∀ᵐ ω ∂P, ∃ U L : StieltjesFunction ℝ,
      let Y (t : ℝ) := if t<0 then 0 else x+M.X (Real.toNNReal t) ω
      (∀ t<0, U t=0 ∧ L t=0) ∧
      (∀ t : ℝ≥0, U t=π.L t ω ∧ L t=π.R t ω) ∧
      (∀ t, Y t-U t+L t∈Icc 0 a) ∧ U.measure ⟂ₘ L.measure ∧ FP Y a U L := by sorry
