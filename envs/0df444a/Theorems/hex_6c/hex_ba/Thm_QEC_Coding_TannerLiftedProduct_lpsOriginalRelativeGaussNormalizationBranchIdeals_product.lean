-- Prove2me | Theorems.hex_6c.hex_ba.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationBranchIdeals_product
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationBranchIdeals_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:31:51.351179+00:00
-- url     : https://prove2.me/theorems/6cba497a-40bc-49b6-8c80-105ce23380bb
-- title:
--   Tanner Lifted Product: lps Original Relative Gauss Normalization Branch Ideals product
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Relative Gauss Normalization Branch Ideals product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussNormalizationBranches.lean#L260-L269
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussNormalizationBranches.lean#L260-L269

import Definitions.hex_1a.hex_a2.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussBranches
import Definitions.hex_05.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussNormalizationBranches
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationBranchIdeals_product
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) (hpN : ¬ p ∣ N)
    (q : Ideal (LPSOriginalGaussAffineOrder N hN p)) [q.IsMaximal] :
    (LPSOriginalRelativeGaussNormalizationLinearBranchIdeal N p hNp h4N hN hpN q) * (LPSOriginalRelativeGaussNormalizationInseparableBranchIdeal N p hNp h4N hN hpN q) = q.map (lpsOriginalRelativeGaussNormalizationCoefficients N p hNp h4N hN hpN) := by sorry
