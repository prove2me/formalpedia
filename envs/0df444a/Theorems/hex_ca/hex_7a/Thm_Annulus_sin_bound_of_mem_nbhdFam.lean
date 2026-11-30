-- Prove2me | Theorems.hex_ca.hex_7a.Thm_Annulus_sin_bound_of_mem_nbhdFam
-- name    : Annulus.sin_bound_of_mem_nbhdFam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:18.977123+00:00
-- url     : https://prove2.me/theorems/ca7a4b37-0e40-5ebe-888e-5b1b9681272c
-- title:
--   Annulus: sin bound of mem nbhd Fam
-- statement:
--   Members of `N(P,Q)` make a small angle with both `P` and `Q`.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean#L42-L60
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Dense.lean#L42-L60

module
public import Definitions.hex_35.hex_3d.Def_PlanksLean_Overlap_Arm
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Annulus.sin_bound_of_mem_nbhdFam (P : ι → Plank) {i j k : ι} (hk : k ∈ nbhdFam P i j) :
    |inner ℝ (J (P i).n) (P k).n| ≤ 3 * |inner ℝ (J (P i).n) (P j).n| ∧
    |inner ℝ (J (P j).n) (P k).n| ≤ 3 * |inner ℝ (J (P i).n) (P j).n| := by sorry
