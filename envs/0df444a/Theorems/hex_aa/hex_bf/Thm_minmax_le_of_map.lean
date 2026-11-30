-- Prove2me | Theorems.hex_aa.hex_bf.Thm_minmax_le_of_map
-- name    : minmax_le_of_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:22.87778+00:00
-- url     : https://prove2.me/theorems/aabf6a7e-e30f-5a02-8768-1ce6694e683c
-- title:
--   minmax le of map: minmax le of map
-- statement:
--   **Comparison of min–max values** along an injective linear map.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8425-L8454
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8425-L8454

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem minmax_le_of_map {S1 S2 : Submodule ℝ (ℂ → ℝ)} {R1 R2 : (ℂ → ℝ) → ENNReal}
    (P : (ℂ → ℝ) →ₗ[ℝ] (ℂ → ℝ)) (hPS : ∀ u ∈ S1, P u ∈ S2)
    (hinj : ∀ u ∈ S1, P u = 0 → u = 0) (hR : ∀ u ∈ S1, u ≠ 0 → R2 (P u) ≤ R1 u) (j : ℕ) :
    minmax S2 R2 j ≤ minmax S1 R1 j := by sorry
