-- Prove2me | Theorems.hex_c5.hex_c6.Thm_Mata2024_Bridges_constantBandCashClipExact
-- name    : Mata2024.Bridges.constantBandCashClipExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:46:41.143669+00:00
-- url     : https://prove2.me/theorems/c5c68c42-9210-5d06-8c0b-e674e2506fb2
-- title:
--   Exact initial cash of a clipped constant-band reflection
-- statement:
--   Exact initial cash of a clipped constant-band reflection. This uses the exact regime-switching model, including allowed zero-width regimes.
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

theorem Mata2024.Bridges.constantBandCashClipExact (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a x : ℝ) (ha : 0 < a) :
    let G (z : ℝ) (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    let v := max 0 (min a x)
    ∀ t : ℝ≥0, Lst (G x) a (t : ℝ) = Lst (G v) a (t : ℝ)+max 0 (x-a) ∧
      Rst (G x) a (t : ℝ) = Rst (G v) a (t : ℝ)+max 0 (-x) := by sorry
