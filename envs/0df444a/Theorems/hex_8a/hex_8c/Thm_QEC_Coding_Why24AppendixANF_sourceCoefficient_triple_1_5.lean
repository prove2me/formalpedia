-- Prove2me | Theorems.hex_8a.hex_8c.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_5
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T13:49:39.216596+00:00
-- url     : https://prove2.me/theorems/8a8c0041-199c-4546-9058-cef13d2181bd
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 5
-- statement:
--   Cubic coefficient certificate with fixed first indices 1, 5.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part07.lean#L76-L95
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part07.lean#L76-L95

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_5 (third : Fin 10)
    (hlt : (5 : Fin 10) < third) :
    sourceTripleCoefficient 1 5 third = cubicGateCoefficient 1 5 third := by sorry
