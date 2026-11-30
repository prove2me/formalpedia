-- Prove2me | Theorems.hex_4c.hex_ca.Thm_Auto_aux_nonWhitneyCorrection_frequency_support
-- name    : Auto.aux_nonWhitneyCorrection_frequency_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:56.909786+00:00
-- url     : https://prove2.me/theorems/4ccaddfe-b5d1-4e88-88f6-410ce9196c55
-- title:
--   Auto: aux non Whitney Correction frequency support
-- statement:
--   The Auto construction uses the aux non Whitney Correction frequency support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3106-L3122
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3106-L3122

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

theorem Auto.aux_nonWhitneyCorrection_frequency_support
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (j : ℤ) :
    Function.support (aux_planeFourier (aux_nonWhitneyCorrection phi0 phi1 a j)) ⊆
      {z : EuclideanSpace ℝ (Fin 2) |
        |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * (aux_nonWhitneyBase a (j - 1))⁻¹} := by sorry
