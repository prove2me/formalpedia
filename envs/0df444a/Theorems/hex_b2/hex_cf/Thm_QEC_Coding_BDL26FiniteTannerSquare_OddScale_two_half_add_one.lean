-- Prove2me | Theorems.hex_b2.hex_cf.Thm_QEC_Coding_BDL26FiniteTannerSquare_OddScale_two_half_add_one
-- name    : QEC.Coding.BDL26FiniteTannerSquare.OddScale.two_half_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:24:32.796717+00:00
-- url     : https://prove2.me/theorems/b2cf75e4-9b67-44e6-9c19-1966827cd36b
-- title:
--   Odd Scale: two half add one
-- statement:
--   The Odd Scale construction uses the two half add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TannerSquare.lean#L903-L906
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/TannerSquare.lean#L903-L906

import Definitions.hex_b6.hex_7f.Def_QEC_Coding_FiniteAlternatingConstruction_Core
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Definitions.hex_c0.hex_29.Def_QEC_Coding_FiniteAlternatingConstruction_TannerSquare
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26FiniteTannerSquare
open BDL26FiniteAlternatingCore
open Module
attribute [instance] TannerSquareData.xFintype TannerSquareData.qFintype
  TannerSquareData.zFintype TannerSquareData.faceFintype
  TannerSquareData.xDecidableEq TannerSquareData.qDecidableEq
  TannerSquareData.zDecidableEq TannerSquareData.faceDecidableEq

theorem QEC.Coding.BDL26FiniteTannerSquare.OddScale.two_half_add_one (S : OddScale) : 2 * S.half + 1 = S.ell := by sorry
