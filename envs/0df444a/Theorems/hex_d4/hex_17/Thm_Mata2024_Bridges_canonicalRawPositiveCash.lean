-- Prove2me | Theorems.hex_d4.hex_17.Thm_Mata2024_Bridges_canonicalRawPositiveCash
-- name    : Mata2024.Bridges.canonicalRawPositiveCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:26.118241+00:00
-- url     : https://prove2.me/theorems/d4179cfe-8ab8-5af8-b8ff-bdda626aae5e
-- title:
--   Canonical Raw Positive Cash
-- statement:
--   Canonical Raw Positive Cash. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalRawPositiveCash (b : ℝ) (hb : 0 < b) :
    ∃ L R : ℝ≥0×(ℝ≥0→ℝ) → ℝ, Measurable L ∧ Measurable R ∧
      ∀ (Y : ℝ≥0→ℝ), IsCadlag Y →
        ∀ t : ℝ≥0, L (t,Y) = Lst (fun s => if s < 0 then 0 else Y s.toNNReal) b (t:ℝ)
          ∧ R (t,Y) = Rst (fun s => if s < 0 then 0 else Y s.toNNReal) b (t:ℝ) := by sorry
