-- Prove2me | Theorems.hex_be.hex_e5.Thm_Auto_aux_mToK_diagonalConvolution
-- name    : Auto.aux_mToK_diagonalConvolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:57:11.623558+00:00
-- url     : https://prove2.me/theorems/bee5280c-5182-5273-acca-400ba8fcfb4f
-- title:
--   Auto: aux m To K diagonal Convolution
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It identifies diagonal convolution on an arbitrary
--   M-coordinate with one-dimensional convolution after the M-to-K map.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2594-L2604
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2594-L2604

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

theorem Auto.aux_mToK_diagonalConvolution
    (k : ℕ) (hk : 1 ≤ k) (rho : MKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (i : Fin k) :
    mToK k hk (diagonalConvolution rho i phi) =
      fun z => ∫ q : ℝ, mToK k hk rho (z.1, z.2 - q) * phi q := by sorry
