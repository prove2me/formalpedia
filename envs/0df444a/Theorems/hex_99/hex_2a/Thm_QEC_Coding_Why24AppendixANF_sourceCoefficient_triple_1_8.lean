-- Prove2me | Theorems.hex_99.hex_2a.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_8
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T13:50:46.909071+00:00
-- url     : https://prove2.me/theorems/992a0797-c843-477b-9a6b-a4ab4cfc67ac
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 8
-- statement:
--   Cubic coefficient certificate with fixed first indices 1, 8.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part08.lean#L87-L109
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part08.lean#L87-L109

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_be.hex_38.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part08
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_8 (third : Fin 10)
    (hlt : (8 : Fin 10) < third) :
    sourceTripleCoefficient 1 8 third = cubicGateCoefficient 1 8 third := by sorry
