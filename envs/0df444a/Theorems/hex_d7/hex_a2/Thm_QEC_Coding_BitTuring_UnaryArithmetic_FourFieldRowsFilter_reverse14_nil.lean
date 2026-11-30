-- Prove2me | Theorems.hex_d7.hex_a2.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FourFieldRowsFilter_reverse14_nil
-- name    : QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter.reverse14_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:07:09.424499+00:00
-- url     : https://prove2.me/theorems/d7a21e25-728b-45ea-840d-96e863995fce
-- title:
--   Four Field Rows Filter: reverse14 nil
-- statement:
--   Actual row-controller instruction, tape simulation, field phase or exact counted transfer.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryFourFieldRowsFilter.lean#L262-L268
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryFourFieldRowsFilter.lean#L262-L268

import Definitions.hex_4e.hex_6c.Def_QEC_Coding_BitTuring_UnaryPrefixProjection
import Definitions.hex_97.hex_4c.Def_QEC_Coding_BitTuring_FixedLiteral
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_d1.hex_56.Def_QEC_Coding_BitTuring_UnaryFourFieldRowsFilter
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
open QEC.Coding.BitTuring Turing StateTransition
variable (P:Machine)

theorem QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter.reverse14_nil (hio:P.input≠P.output) (f:Bool) (h:Option Bool) (O:List Bool) :
 TM2.step (program P) (cfg P 14 f h [] O [] [] [])=some ((machine P).halt O):= by sorry
