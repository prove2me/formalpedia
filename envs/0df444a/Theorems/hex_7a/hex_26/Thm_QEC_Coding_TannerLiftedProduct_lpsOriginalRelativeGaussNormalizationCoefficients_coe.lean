-- Prove2me | Theorems.hex_7a.hex_26.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationCoefficients_coe
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationCoefficients_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:31:46.60261+00:00
-- url     : https://prove2.me/theorems/7a26c55f-3b6e-4a47-8a6a-a163837a9a60
-- title:
--   Tanner Lifted Product: lps Original Relative Gauss Normalization Coefficients coe
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Relative Gauss Normalization Coefficients coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussNormalizationBranches.lean#L80-L86
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussNormalizationBranches.lean#L80-L86

import Definitions.hex_1a.hex_a2.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussBranches
import Definitions.hex_05.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussNormalizationBranches
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationCoefficients_coe
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (c : LPSOriginalGaussAffineOrder N hN p) :
    (lpsOriginalRelativeGaussNormalizationCoefficients N p hNp h4N hN hpN c).val.val =
      (lpsOriginalGaussAffineToGenerated N hN p c).val := by sorry
