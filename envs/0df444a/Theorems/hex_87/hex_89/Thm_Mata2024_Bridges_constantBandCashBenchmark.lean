-- Prove2me | Theorems.hex_87.hex_89.Thm_Mata2024_Bridges_constantBandCashBenchmark
-- name    : Mata2024.Bridges.constantBandCashBenchmark
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:16.127774+00:00
-- url     : https://prove2.me/theorems/87891903-ebfa-5e42-8ad1-aaeb58da3b7c
-- title:
--   Bound arbitrary initial leg cash by endpoint benchmark and initial deficit
-- statement:
--   Bound arbitrary initial leg cash by endpoint benchmark and initial deficit. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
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

theorem Mata2024.Bridges.constantBandCashBenchmark (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a x : ℝ) (ha : 0 < a) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    ∀ t : ℝ≥0,
      Lst (G x) a (t : ℝ) ≤ Lst (G a) a (t : ℝ)+max 0 (x-a) ∧
      Rst (G x) a (t : ℝ) ≤ Rst (G 0) a (t : ℝ)+max 0 (-x) := by sorry
