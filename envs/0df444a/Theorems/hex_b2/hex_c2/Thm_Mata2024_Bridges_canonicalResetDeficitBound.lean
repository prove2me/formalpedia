-- Prove2me | Theorems.hex_b2.hex_c2.Thm_Mata2024_Bridges_canonicalResetDeficitBound
-- name    : Mata2024.Bridges.canonicalResetDeficitBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:44:51.304841+00:00
-- url     : https://prove2.me/theorems/b2c215d0-1fcc-5b07-84ee-4eeafb0dd582
-- title:
--   The canonical injection after a switch is controlled by its previous leg
-- statement:
--   The canonical injection after a switch is controlled by its previous leg. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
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

theorem Mata2024.Bridges.canonicalResetDeficitBound (Y : ℝ≥0→ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y)
    (a z m : ℝ) (h : ℝ≥0) (hh : 0 < h)
    (ha : 0 < a ∨ a=0 ∧ LocallyBoundedVariationOn Y univ)
    (C : ℝ≥0∞) (hf : C < ⊤)
    (hC : ∀ s ≤ h, ENNReal.ofReal (|Y s|) ≤ C) :
    let G (t : ℝ) := if t < 0 then 0 else z+Y t.toNNReal
    let l (t : ℝ) := if 0 < a then Lst G a (t.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 t.toNNReal+Y t.toNNReal)/2+max z 0
    let r (t : ℝ) := if 0 < a then Rst G a (t.toNNReal:ℝ)
      else (variationOnFromTo Y univ 0 t.toNNReal-Y t.toNNReal)/2+max (-z) 0
    let v := z+Y h+m-leftLim l (h:ℝ)+leftLim r (h:ℝ)
    ENNReal.ofReal (max 0 (-v)) ≤ 2*(C+ENNReal.ofReal (|m|)) := by sorry
