-- Prove2me | Theorems.hex_9b.hex_30.Thm_Auto_aux_fourierReal_diagonalSlice
-- name    : Auto.aux_fourierReal_diagonalSlice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:19:09.141278+00:00
-- url     : https://prove2.me/theorems/9b304f34-32dc-5e69-89b4-ccee22b02ff0
-- title:
--   Auto: aux fourier Real diagonal Slice
-- statement:
--   The Fourier transform of a diagonal line integral is the anti-diagonal slice in frequency.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1677-L1754
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1677-L1754

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_fourierReal_diagonalSlice (f : RealPlane → ℝ) (hf : MemW0 f)
    (ξ : ℝ) :
    aux_fourierReal (fun z : ℝ => ∫ p : ℝ, f (z + p, p)) ξ =
      aux_fourierPlane f (ξ, -ξ) := by sorry
