-- Prove2me | Theorems.hex_67.hex_c0.Thm_Auto_aux_measurePreserving_scalarCauchyShear
-- name    : Auto.aux_measurePreserving_scalarCauchyShear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:00:23.285042+00:00
-- url     : https://prove2.me/theorems/67c06def-0514-5d3c-bd71-6e67da24bb60
-- title:
--   Auto: aux measure Preserving scalar Cauchy Shear
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3026-L3045
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3026-L3045

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_measurePreserving_scalarCauchyShear :
    MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) volume volume := by sorry
