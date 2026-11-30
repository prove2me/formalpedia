-- Prove2me | Theorems.hex_c6.hex_06.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_first_6
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_first_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T01:07:03.66932+00:00
-- url     : https://prove2.me/theorems/c606bae5-ef4c-425c-b23c-f9d553dad573
-- title:
--   Why24 Appendix ANF: source Coefficient triple first 6
-- statement:
--   Cubic coefficient certificate with fixed first index 6.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Certificate.lean#L154-L175
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Certificate.lean#L154-L175

import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
import Definitions.hex_0e.hex_d1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part01
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
import Definitions.hex_9c.hex_24.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part03
import Definitions.hex_52.hex_37.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part04
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
import Definitions.hex_a9.hex_09.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part06
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
import Definitions.hex_be.hex_38.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part08
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
import Definitions.hex_ff.hex_bb.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part11
import Definitions.hex_0e.hex_dc.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part12
import Definitions.hex_d0.hex_84.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part13
import Definitions.hex_18.hex_e3.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part14
import Definitions.hex_ec.hex_8b.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part15
import Definitions.hex_da.hex_65.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Certificate
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_first_6 (second third : Fin 10)
    (hfirst : (6 : Fin 10) < second) (hsecond : second < third) :
    sourceTripleCoefficient 6 second third = cubicGateCoefficient 6 second third := by sorry
