-- Prove2me | Theorems.hex_99.hex_cd.Thm_QEC_Coding_BitTuring_UnaryArithmetic_QuaternionAssembly_output_eq_field
-- name    : QEC.Coding.BitTuring.UnaryArithmetic.QuaternionAssembly.output_eq_field
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T08:15:59.607059+00:00
-- url     : https://prove2.me/theorems/99cd44be-2aa9-4ec9-b459-3b5c94507f61
-- title:
--   Quaternion Assembly: output eq field
-- statement:
--   Exact canonical field values computed by the whole actual arithmetic assembly.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryQuaternionMatrix.lean#L412-L418
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryQuaternionMatrix.lean#L412-L418

import Definitions.hex_17.hex_2d.Def_QEC_Coding_BitTuring_UnaryModularAdjugate
import Definitions.hex_3a.hex_66.Def_QEC_Coding_BitTuring_UnaryModularProduct
import Definitions.hex_d9.hex_58.Def_QEC_Coding_BitTuring_UnaryModularSum
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_fa.hex_eb.Def_QEC_Coding_BitTuring_UnaryInverseInput
import Definitions.hex_98.hex_70.Def_QEC_Coding_BitTuring_RetainedInput
import Definitions.hex_6f.hex_1a.Def_QEC_Coding_BitTuring_ModulusQuery
import Definitions.hex_4f.hex_24.Def_QEC_Coding_BitTuring_BitDelimiters
import Mathlib.Tactic.Linarith
import Definitions.hex_ca.hex_0a.Def_QEC_Coding_BitTuring_UnaryQuaternionMatrix
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.QuaternionAssembly
open Turing StateTransition FieldProjection
open Turing StateTransition FieldProjection

theorem QEC.Coding.BitTuring.UnaryArithmetic.QuaternionAssembly.output_eq_field (q:ℕ) (hq:0<q) (s y d c b a:ZMod q) :
    output s.val y.val d.val c.val b.val a.val q=raw
      [((y*d+a)*s).val,((-(y*b)+c)*s).val,((-c+-(y*b))*s).val,((-(y*d)+a)*s).val] := by sorry
