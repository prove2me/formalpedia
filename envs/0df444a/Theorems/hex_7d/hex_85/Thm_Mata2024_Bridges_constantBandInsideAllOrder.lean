-- Prove2me | Theorems.hex_7d.hex_85.Thm_Mata2024_Bridges_constantBandInsideAllOrder
-- name    : Mata2024.Bridges.constantBandInsideAllOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:14:40.828548+00:00
-- url     : https://prove2.me/theorems/7d85e490-27e1-568a-a9fd-88a7b7364acd
-- title:
--   Same-band cash and reserve order for in-band starts
-- statement:
--   Same-band cash and reserve order for in-band starts. This uses the exact regime-switching model, including allowed zero-width regimes.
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

theorem Mata2024.Bridges.constantBandInsideAllOrder (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a x y : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxy : x ≤ y) (hyB : y ≤ a) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    ∀ t : ℝ≥0, Lst (G x) a (t : ℝ) ≤ Lst (G y) a (t : ℝ) ∧
      Rst (G y) a (t : ℝ) ≤ Rst (G x) a (t : ℝ) ∧
      x+Y t-Lst (G x) a (t : ℝ)+Rst (G x) a (t : ℝ) ≤
        y+Y t-Lst (G y) a (t : ℝ)+Rst (G y) a (t : ℝ) := by sorry
