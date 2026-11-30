-- Prove2me | Theorems.hex_7b.hex_d3.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_5_6_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_5_6_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:10:02.22925+00:00
-- url     : https://prove2.me/theorems/7bd3649f-8a17-43ac-9b4f-762159655ebd
-- title:
--   Why24 Appendix ANF: source Coefficient triple 5 6 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 5 6 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part15.lean#L20-L22
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part15.lean#L20-L22

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ec.hex_8b.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part15
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_5_6_9 :
    sourceTripleCoefficient 5 6 9 = cubicGateCoefficient 5 6 9 := by sorry
