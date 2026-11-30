-- Prove2me | Theorems.hex_5c.hex_7d.Thm_QEC_Coding_BDL26TannerLocalRegularity_qToXSubdivisionEdge_start
-- name    : QEC.Coding.BDL26TannerLocalRegularity.qToXSubdivisionEdge_start
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:27:48.954455+00:00
-- url     : https://prove2.me/theorems/5c7de3df-5f4b-4470-97cf-0c313736eee6
-- title:
--   BDL26 Tanner Local Regularity: q To XSubdivision Edge start
-- statement:
--   The BDL26 Tanner Local Regularity construction uses the q To XSubdivision Edge start property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LocalRegularity.lean#L2621-L2638
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LocalRegularity.lean#L2621-L2638

import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
import Definitions.hex_a5.hex_55.Def_QEC_Coding_FiniteAlternatingConstruction_LocalRegularity
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26TannerLocalRegularity
open Module
open BDL26FiniteAlternatingCore
open BDL26FiniteTannerSquare
universe u

theorem QEC.Coding.BDL26TannerLocalRegularity.qToXSubdivisionEdge_start
    (P : TannerSquarePresentation) (A : TannerSquareAdmissible P)
    (q : P.Q) (x : P.X) (hxq : P.xq x q = true)
    (S : OddScale) (edge : QSubdivisionEdge P q S) :
    qToXSubdivisionVertex P A q x hxq S (qSubdivisionEdgeStart P q S edge) =
      subdivisionEdgeStart P x S
        (qToXSubdivisionBoundaryEdge P q x hxq S edge).1 := by sorry
