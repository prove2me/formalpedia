-- Prove2me | Theorems.hex_74.hex_b6.Thm_Mata2024_Bridges_canonicalLegStieltjesPair
-- name    : Mata2024.Bridges.canonicalLegStieltjesPair
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:40:44.457393+00:00
-- url     : https://prove2.me/theorems/74b6ba52-64e2-5ff6-9c8b-dfbc45dcaedf
-- title:
--   Canonical Stieltjes regulators for each local band
-- statement:
--   Canonical Stieltjes regulators for each local band. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalLegStieltjesPair (Y : ℝ≥0 → ℝ) (hy0 : Y 0 = 0) (hy : IsCadlag Y) (b x : ℝ)
    (hb : 0 < b ∨ b = 0 ∧ LocallyBoundedVariationOn Y univ) :
    let y (t : ℝ) := if t < 0 then 0 else x+Y t.toNNReal
    let Q := variationOnFromTo Y univ 0
    let l (t : ℝ≥0) := if 0 < b then Lst y b (t : ℝ) else (Q t+Y t)/2+max x 0
    let r (t : ℝ≥0) := if 0 < b then Rst y b (t : ℝ) else (Q t-Y t)/2+max (-x) 0
    ∃ U V : StieltjesFunction ℝ, (∀ t < 0, U t = 0) ∧ (∀ t < 0, V t = 0) ∧
      (∀ t : ℝ≥0, U (t : ℝ) = l t ∧ V (t : ℝ) = r t) ∧
      (∀ t : ℝ, y t-U t+V t ∈ Icc 0 b) ∧
      U.measure {t | y t-U t+V t < b} = 0 ∧ V.measure {t | 0 < y t-U t+V t} = 0 ∧
      U.measure ⟂ₘ V.measure := by sorry
