-- Prove2me | Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0
-- name    : Auto.aux_realConvolution_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:56:57.306628+00:00
-- url     : https://prove2.me/theorems/ab8c0bf3-dcba-5c34-ba9f-79275c076262
-- title:
--   Auto: aux real Convolution mem W0
-- statement:
--   Auxiliary `W₀` closure for ordinary one-dimensional convolution.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L745-L749
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L745-L749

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

theorem Auto.aux_realConvolution_memW0 (phi psi : ℝ → ℝ) (hphi : MemW0 phi)
    (hpsi : MemW0 psi) : MemW0 (realConvolution phi psi) := by sorry
