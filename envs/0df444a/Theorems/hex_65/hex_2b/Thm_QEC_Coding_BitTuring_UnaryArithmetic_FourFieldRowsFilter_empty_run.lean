-- Prove2me | Theorems.hex_65.hex_2b.Thm_QEC_Coding_BitTuring_UnaryArithmetic_FourFieldRowsFilter_empty_run
-- name    : QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter.empty_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:12:33.126789+00:00
-- url     : https://prove2.me/theorems/652bbd70-1a29-4c2c-a270-411b413f5736
-- title:
--   Four Field Rows Filter: empty run
-- statement:
--   Actual row-controller instruction, tape simulation, field phase or exact counted transfer.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryFourFieldRowsFilter.lean#L504-L519
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/BitTuring/UnaryFourFieldRowsFilter.lean#L504-L519

import Definitions.hex_4e.hex_6c.Def_QEC_Coding_BitTuring_UnaryPrefixProjection
import Definitions.hex_97.hex_4c.Def_QEC_Coding_BitTuring_FixedLiteral
import Definitions.hex_2e.hex_e3.Def_QEC_Coding_BitTuring_UnaryFieldProjection
import Definitions.hex_d1.hex_56.Def_QEC_Coding_BitTuring_UnaryFourFieldRowsFilter
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter
open QEC.Coding.BitTuring QEC.Coding.BitTuring.UnaryArithmetic Turing StateTransition FieldProjection
variable (P:Machine)

theorem QEC.Coding.BitTuring.UnaryArithmetic.FourFieldRowsFilter.empty_run (hio:P.input≠P.output) (q:ℕ) (C:List Bool):
 (next P)^[2*(q+1)+C.tail.length+4]
  (some (cfg P 0 false none (qword q) [] [] C []))=
 some ((machine P).halt C.tail.reverse):= by sorry
