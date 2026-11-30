-- Prove2me | Theorems.hex_bf.hex_ea.Thm_QEC_Coding_TannerLiftedProduct_lpsPrefixTerm_reducedPrefixEquiv
-- name    : QEC.Coding.TannerLiftedProduct.lpsPrefixTerm_reducedPrefixEquiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T10:23:24.63579+00:00
-- url     : https://prove2.me/theorems/bfea65fe-cfea-4663-b8d6-4d298dd92cea
-- title:
--   Tanner Lifted Product: lps Prefix Term reduced Prefix Equiv
-- statement:
--   The Tanner Lifted Product construction uses the lps Prefix Term reduced Prefix Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSReducedWords.lean#L493-L504
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/ExpanderCodes/LPSReducedWords.lean#L493-L504

import Definitions.hex_ef.hex_5c.Def_QEC_Coding_ExpanderCodes_CayleyWordTrace
import Definitions.hex_40.hex_24.Def_QEC_Coding_ExpanderCodes_JacobiFourSquareCount
import Definitions.hex_18.hex_37.Def_QEC_Coding_ExpanderCodes_LPSReducedWords
set_option autoImplicit false
open scoped MatrixGroups
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
variable {p : ℕ}

theorem QEC.Coding.TannerLiftedProduct.lpsPrefixTerm_reducedPrefixEquiv
    (a : LPSResiduePrime p) (n : ℕ)
    (pair : {pair : LPSGeneratorIndex p ×
        LPSReducedWord a.degreePrime.pos (n + 1) //
      LPSPrefixIsReduced a n pair}) :
    lpsPrefixTerm a pair.1 =
      MonoidAlgebra.single
        (cayleyVectorWordProduct (lpsQuaternionLabel a)
          (lpsReducedWordPrefixEquiv a.degreePrime n pair).1) 1 := by sorry
