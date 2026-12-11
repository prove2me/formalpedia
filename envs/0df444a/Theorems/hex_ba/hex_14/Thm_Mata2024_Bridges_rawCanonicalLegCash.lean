-- Prove2me | Theorems.hex_ba.hex_14.Thm_Mata2024_Bridges_rawCanonicalLegCash
-- name    : Mata2024.Bridges.rawCanonicalLegCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:58.263781+00:00
-- url     : https://prove2.me/theorems/ba147d3b-d079-521e-b86f-712f47d7483a
-- title:
--   Raw Canonical Leg Cash
-- statement:
--   Raw Canonical Leg Cash. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawCanonicalLegCash (b : ℝ) :
    ∃ L R : ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ, Measurable L ∧ Measurable R ∧
      ∀ (x : ℝ) (Y : ℝ≥0→ℝ), IsCadlag Y → ∀ t : ℝ≥0,
        let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
        L (t,x,Y) = (if 0 < b then Lst y b (t : ℝ)
          else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0) ∧
        R (t,x,Y) = (if 0 < b then Rst y b (t : ℝ)
          else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0) := by sorry
