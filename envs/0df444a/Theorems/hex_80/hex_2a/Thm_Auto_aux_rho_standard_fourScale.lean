-- Prove2me | Theorems.hex_80.hex_2a.Thm_Auto_aux_rho_standard_fourScale
-- name    : Auto.aux_rho_standard_fourScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:55.419469+00:00
-- url     : https://prove2.me/theorems/802a6f1d-fc20-5813-b9e8-f9369905cd2a
-- title:
--   Auto: aux rho standard four Scale
-- statement:
--   The Auto construction uses the aux rho standard four Scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L155-L182
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L155-L182

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_rho_standard_fourScale (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ)
    (hmuMinus : 0 < muMinus) (hmuPlus : 0 < muPlus)
    (hlambdaMinus : 0 < lambdaMinus) (hlambdaPlus : 0 < lambdaPlus)
    (hscales : 2 * muMinus ≤ 2 * lambdaMinus ∧ 2 * lambdaMinus ≤ lambdaPlus ∧
      lambdaPlus ≤ muPlus) (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) :
    MemW0 (fourScaleGaussianRho
      (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
      muMinus muPlus lambdaMinus lambdaPlus nu) ∧
      ∀ x : ℝ, ‖fourScaleGaussianRho
        (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)))
        muMinus muPlus lambdaMinus lambdaPlus nu x‖ ≤
        (2 : ℝ) ^ 18 * C_fourScaleGaussianKernel 2 *
          (scaledBracketBump 2 lambdaMinus x + scaledBracketBump 2 lambdaPlus x) := by sorry
