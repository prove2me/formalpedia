-- Prove2me | Theorems.hex_aa.hex_a1.Thm_Auto_diagonalConvolution_memW0
-- name    : Auto.diagonalConvolution_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:29:21.314244+00:00
-- url     : https://prove2.me/theorems/aaa15a32-2f81-5909-91cc-210a85ac7cea
-- title:
--   Auto: diagonal Convolution mem W0
-- statement:
--   Auxiliary for Propositions `Auto.cauchySchwarzKernel_memW0` and
--   `Auto.doublyCauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzKernel_memW0` and
--   `doublyCauchySchwarzKernel_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L721-L742
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L721-L742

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

theorem Auto.diagonalConvolution_memW0 (k : ℕ) (rho : MKernel k) (hrho : MemW0 rho)
    (i : Fin k) (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    MemW0 (diagonalConvolution rho i phi) := by sorry
