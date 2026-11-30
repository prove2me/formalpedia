-- Prove2me | Theorems.hex_91.hex_bb.Thm_Auto_aux_enorm_fintype_prod
-- name    : Auto.aux_enorm_fintype_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:38:27.200307+00:00
-- url     : https://prove2.me/theorems/91bb0d76-8f6f-4a26-b9e8-1258047d3d5d
-- title:
--   Auto: aux enorm fintype prod
-- statement:
--   Auxiliary multiplicativity of the extended norm over a finite product of real factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1965-L1972
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L1965-L1972

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_enorm_fintype_prod {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ‖∏ i, f i‖ₑ = ∏ i, ‖f i‖ₑ := by sorry
