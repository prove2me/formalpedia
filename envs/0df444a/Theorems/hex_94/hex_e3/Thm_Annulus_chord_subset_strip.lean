-- Prove2me | Theorems.hex_94.hex_e3.Thm_Annulus_chord_subset_strip
-- name    : Annulus.chord_subset_strip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:30.75438+00:00
-- url     : https://prove2.me/theorems/94e32b93-5b5a-55b2-bbd3-e5bff583f3ff
-- title:
--   Annulus: chord subset strip
-- statement:
--   Points of the second chord are within `2ρ sin β` of `ℓ_P`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L116-L136
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Hull.lean#L116-L136

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.chord_subset_strip {P Q : Plank} {c : Plane} (hcP : c ∈ P.centerLine)
    (hcQ : c ∈ chord Q) :
    chord Q ⊆ {x | |inner ℝ x P.n - P.mid| ≤ 2 * kRho * |inner ℝ (J P.n) Q.n|} := by sorry
