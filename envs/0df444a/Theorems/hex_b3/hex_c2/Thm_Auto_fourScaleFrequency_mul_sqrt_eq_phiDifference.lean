-- Prove2me | Theorems.hex_b3.hex_c2.Thm_Auto_fourScaleFrequency_mul_sqrt_eq_phiDifference
-- name    : Auto.fourScaleFrequency_mul_sqrt_eq_phiDifference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:31.057213+00:00
-- url     : https://prove2.me/theorems/b3c238dc-26b1-5e09-9e9a-23e9cd565166
-- title:
--   Auto: four Scale Frequency mul sqrt eq phi Difference
-- statement:
--   The Auto construction uses the four Scale Frequency mul sqrt eq phi Difference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L165-L188
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L165-L188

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

theorem Auto.fourScaleFrequency_mul_sqrt_eq_phiDifference
    (phiHat : ℝ → ℂ) (muMinus muPlus lambdaMinus lambdaPlus u : ℝ)
    (hmuMinus : 0 < muMinus) (hmuScale : 2 * muMinus ≤ muPlus) :
    fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus
        (-(1 / 2 : ℝ)) u *
      (Real.sqrt (Auto.gaussian (muMinus * u) -
        Auto.gaussian (muPlus * u)) : ℂ) =
      phiHat (lambdaMinus * u) - phiHat (lambdaPlus * u) := by sorry
