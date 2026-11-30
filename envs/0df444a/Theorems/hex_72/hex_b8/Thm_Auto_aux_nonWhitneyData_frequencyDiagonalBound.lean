-- Prove2me | Theorems.hex_72.hex_b8.Thm_Auto_aux_nonWhitneyData_frequencyDiagonalBound
-- name    : Auto.aux_nonWhitneyData_frequencyDiagonalBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:58:38.998155+00:00
-- url     : https://prove2.me/theorems/72b83fcd-9e6e-56e6-b88c-058b7d96a6f0
-- title:
--   Auto: aux non Whitney Data frequency Diagonal Bound
-- statement:
--   The Auto construction uses the aux non Whitney Data frequency Diagonal Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3124-L3139
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3124-L3139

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

theorem Auto.aux_nonWhitneyData_frequencyDiagonalBound
    (a : ℤ → ℝ) (ha : SpacedSequence a) (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1)
    (hcancel : ∀ (j : ℤ) (xi : ℝ),
      aux_fourierPlane (aux_nonWhitneyCorrection phi0 phi1 a j) (xi, -xi) = 0) :
    aux_frequencyDiagonalBound (aux_nonWhitneyData a ha phi0 phi1 hpair hcancel) := by sorry
