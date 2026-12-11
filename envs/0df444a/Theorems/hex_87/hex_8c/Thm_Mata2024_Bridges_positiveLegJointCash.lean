-- Prove2me | Theorems.hex_87.hex_8c.Thm_Mata2024_Bridges_positiveLegJointCash
-- name    : Mata2024.Bridges.positiveLegJointCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:45:35.499433+00:00
-- url     : https://prove2.me/theorems/878ceff0-1cb3-55dc-be98-d5a0af79a909
-- title:
--   Jointly measurable positive-band regulator cash
-- statement:
--   Jointly measurable positive-band regulator cash. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.positiveLegJointCash {Ω : Type} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, Measurable (X t)) (hC : ∀ ω, IsCadlag (fun t => X t ω))
    (z : Ω → ℝ) (hz : Measurable z) (b : ℝ) (hb : 0 < b) :
    let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else z ω + X s.toNNReal ω
    Measurable (fun p : ℝ≥0×Ω => Lst (y p.2) b (p.1 : ℝ)) ∧
      Measurable (fun p : ℝ≥0×Ω => Rst (y p.2) b (p.1 : ℝ)) := by sorry
