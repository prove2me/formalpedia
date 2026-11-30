-- Prove2me | Theorems.hex_97.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGaussMaximalResidue_coordinates_generate
-- name    : QEC.Coding.TannerLiftedProduct.lpsOriginalGaussMaximalResidue_coordinates_generate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T10:57:20.773105+00:00
-- url     : https://prove2.me/theorems/97551e2a-37a4-4a2f-aab1-09e81a1877df
-- title:
--   Tanner Lifted Product: lps Original Gauss Maximal Residue coordinates generate
-- statement:
--   The Tanner Lifted Product construction uses the lps Original Gauss Maximal Residue coordinates generate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussFrobeniusDescent.lean#L97-L106
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSOriginalRelativeGaussFrobeniusDescent.lean#L97-L106

import Definitions.hex_47.hex_af.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussSecondBranches
import Definitions.hex_06.hex_bd.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussFrobeniusDescent
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section

theorem QEC.Coding.TannerLiftedProduct.lpsOriginalGaussMaximalResidue_coordinates_generate
    (N : ℕ) [NeZero N] (hN : 0 < N) (p : ℕ) [Fact p.Prime]
    (q : Ideal (LPSOriginalGaussAffineOrder N hN p)) [q.IsMaximal] :
    letI : Field (LPSOriginalGaussAffineOrder N hN p ⧸ q) := Ideal.Quotient.field q
    Subfield.closure {lpsOriginalGaussMaximalResidueJ N hN p q,
      lpsOriginalGaussMaximalResidueJN N hN p q} = ⊤ := by sorry
