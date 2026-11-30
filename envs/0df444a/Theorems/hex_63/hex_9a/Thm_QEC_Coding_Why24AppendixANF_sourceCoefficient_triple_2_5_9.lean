-- Prove2me | Theorems.hex_63.hex_9a.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_5_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_5_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T01:04:35.255121+00:00
-- url     : https://prove2.me/theorems/639a2c6e-d5f4-4c30-a57c-710dedae7494
-- title:
--   Why24 Appendix ANF: source Coefficient triple 2 5 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 2 5 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part10.lean#L71-L73
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part10.lean#L71-L73

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_99.hex_8e.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part10
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_5_9 :
    sourceTripleCoefficient 2 5 9 = cubicGateCoefficient 2 5 9 := by sorry
