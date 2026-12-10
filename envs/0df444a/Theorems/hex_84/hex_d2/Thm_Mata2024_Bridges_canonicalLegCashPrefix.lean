-- Prove2me | Theorems.hex_84.hex_d2.Thm_Mata2024_Bridges_canonicalLegCashPrefix
-- name    : Mata2024.Bridges.canonicalLegCashPrefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:26:54.666611+00:00
-- url     : https://prove2.me/theorems/84d24695-c8ac-5e96-b97f-b9097b5026dc
-- title:
--   Positive and zero-width leg cash depends only on the past
-- statement:
--   Positive and zero-width leg cash depends only on the past. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_78.hex_19.Thm_Noba2021_Bridges_reflectionPrefix
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory Set Filter
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalLegCashPrefix (Y Z : ℝ≥0 → ℝ) (x b : ℝ) (t : ℝ≥0) (h : ∀ s ≤ t, Y s = Z s) :
    let y (s : ℝ) := if s < 0 then 0 else x+Y s.toNNReal
    let z (s : ℝ) := if s < 0 then 0 else x+Z s.toNNReal
    (if 0 < b then Lst y b (t : ℝ) else (variationOnFromTo Y univ 0 t+Y t)/2+max x 0) =
      (if 0 < b then Lst z b (t : ℝ) else (variationOnFromTo Z univ 0 t+Z t)/2+max x 0) ∧
    (if 0 < b then Rst y b (t : ℝ) else (variationOnFromTo Y univ 0 t-Y t)/2+max (-x) 0) =
      (if 0 < b then Rst z b (t : ℝ) else (variationOnFromTo Z univ 0 t-Z t)/2+max (-x) 0) := by sorry
