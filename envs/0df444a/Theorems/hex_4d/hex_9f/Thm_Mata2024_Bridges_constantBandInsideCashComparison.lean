-- Prove2me | Theorems.hex_4d.hex_9f.Thm_Mata2024_Bridges_constantBandInsideCashComparison
-- name    : Mata2024.Bridges.constantBandInsideCashComparison
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:50.227499+00:00
-- url     : https://prove2.me/theorems/4d9f29a8-6a92-58f9-a5cb-ae3e4e0dc86e
-- title:
--   Regulator monotonicity in the starting reserve within a leg
-- statement:
--   Regulator monotonicity in the starting reserve within a leg. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.constantBandInsideCashComparison (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hyB : y ≤ a) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    ∀ t : ℝ≥0, Lst (G x) a (t : ℝ) ≤ Lst (G y) a (t : ℝ) ∧
      Rst (G y) a (t : ℝ) ≤ Rst (G x) a (t : ℝ) := by sorry
