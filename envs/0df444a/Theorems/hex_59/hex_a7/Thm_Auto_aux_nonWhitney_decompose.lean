-- Prove2me | Theorems.hex_59.hex_a7.Thm_Auto_aux_nonWhitney_decompose
-- name    : Auto.aux_nonWhitney_decompose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T02:44:31.260454+00:00
-- url     : https://prove2.me/theorems/59a7c8c8-9716-4888-91a7-6a10d16f4a33
-- title:
--   Auto: aux non Whitney decompose
-- statement:
--   The original non-Whitney sequence splits into its telescoping and
--   transverse components.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2214-L2227
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2214-L2227

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_nonWhitney_decompose (phi0 phi1 : SchwartzMap ℝ ℝ)
    (a : ℤ → ℝ) :
    aux_nonWhitneySequence phi0 phi1 a =
      fun j => aux_oneScaleWindowSequence phi0 a j +
        aux_liftPlaneKernel (aux_nonWhitneyCorrection phi0 phi1 a j) := by sorry
