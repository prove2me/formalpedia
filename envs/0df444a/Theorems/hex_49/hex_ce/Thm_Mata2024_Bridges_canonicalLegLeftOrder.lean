-- Prove2me | Theorems.hex_49.hex_ce.Thm_Mata2024_Bridges_canonicalLegLeftOrder
-- name    : Mata2024.Bridges.canonicalLegLeftOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:13:27.512005+00:00
-- url     : https://prove2.me/theorems/49ce626e-4396-5b6a-9754-2d14cf31a4b2
-- title:
--   Same-band cash and reserve order at the left of a switching epoch
-- statement:
--   Same-band cash and reserve order at the left of a switching epoch. This uses the exact regime-switching model, including allowed zero-width regimes.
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

theorem Mata2024.Bridges.canonicalLegLeftOrder (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (b x y : ℝ) (hb : 0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) (hxy : x ≤ y) :
    let G (z : ℝ) (s : ℝ) := if s < 0 then 0 else z+Y s.toNNReal
    let l (z s : ℝ) := if 0 < b then Lst (G z) b (s.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 s.toNNReal+Y s.toNNReal)/2+max z 0
    let r (z s : ℝ) := if 0 < b then Rst (G z) b (s.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 s.toNNReal-Y s.toNNReal)/2+max (-z) 0
    ∀ d > 0, leftLim (l x) d ≤ leftLim (l y) d ∧ leftLim (r y) d ≤ leftLim (r x) d ∧
      x-leftLim (l x) d+leftLim (r x) d ≤ y-leftLim (l y) d+leftLim (r y) d := by sorry
