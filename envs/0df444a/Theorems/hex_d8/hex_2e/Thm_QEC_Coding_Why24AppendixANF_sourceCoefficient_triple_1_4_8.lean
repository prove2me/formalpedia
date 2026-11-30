-- Prove2me | Theorems.hex_d8.hex_2e.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_4_8
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_4_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:52:42.284708+00:00
-- url     : https://prove2.me/theorems/d82ef518-e9dc-4851-9b2f-c96b525d4545
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 4 8
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 1 4 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part07.lean#L25-L27
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part07.lean#L25-L27

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ea.hex_15.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part07
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_4_8 :
    sourceTripleCoefficient 1 4 8 = cubicGateCoefficient 1 4 8 := by sorry
