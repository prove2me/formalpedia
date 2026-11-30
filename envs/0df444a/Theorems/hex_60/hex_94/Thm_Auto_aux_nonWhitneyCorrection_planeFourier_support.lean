-- Prove2me | Theorems.hex_60.hex_94.Thm_Auto_aux_nonWhitneyCorrection_planeFourier_support
-- name    : Auto.aux_nonWhitneyCorrection_planeFourier_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:22.283296+00:00
-- url     : https://prove2.me/theorems/6094ea70-23d3-555a-90a7-9a9586f0f0f5
-- title:
--   Auto: aux non Whitney Correction plane Fourier support
-- statement:
--   The Fourier support of the correction lies in the transverse diagonal strip.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2906-L2990
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L2906-L2990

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

theorem Auto.aux_nonWhitneyCorrection_planeFourier_support
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) :
    Function.support (aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j)) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ 2 * (a (j - 1))⁻¹} := by sorry
