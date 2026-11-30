-- Prove2me | Theorems.hex_5f.hex_39.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_3_8
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:39:37.723201+00:00
-- url     : https://prove2.me/theorems/5f397500-cbbd-4bcb-acce-b709cdb6ed48
-- title:
--   Why24 Appendix ANF: source Coefficient triple 0 3 8
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 0 3 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part02.lean#L30-L32
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part02.lean#L30-L32

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_7d.hex_62.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part02
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_3_8 :
    sourceTripleCoefficient 0 3 8 = cubicGateCoefficient 0 3 8 := by sorry
