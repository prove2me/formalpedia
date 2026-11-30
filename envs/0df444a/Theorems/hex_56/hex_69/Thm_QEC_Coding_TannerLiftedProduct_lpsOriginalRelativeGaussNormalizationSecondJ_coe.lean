-- Prove2me | Theorems.hex_56.hex_69.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalRelativeGaussNormalizationSecondJ_coe
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationSecondJ_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:36:41.18518+00:00
-- url     : https://prove2.me/theorems/5669b657-cde1-4c91-a82c-2fb519649ca5
-- title:
--   Tanner Lifted Product: lps Original Relative Gauss Normalization Second J coe
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Relative Gauss Normalization Second J coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussSecondCoordinates.lean#L142-L147
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussSecondCoordinates.lean#L142-L147

import Definitions.hex_05.hex_3d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussNormalizationBranches
import Definitions.hex_67.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalSecondIntegerHecke
import Definitions.hex_5e.hex_6d.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalRelativeGaussNormalizationSecondJ_coe
    (N p : ℕ) [NeZero N] [NeZero p] [NeZero (N*p)] [Fact p.Prime]
    (hNp : p.Coprime N) (h4N : 4 ∣ N) (hN : 0 < N) :
    (lpsOriginalRelativeGaussNormalizationSecondJ N p hNp h4N hN).val.val =
      lpsOriginalJNInFractionField p (Fact.out : p.Prime).pos := by sorry
