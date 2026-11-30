-- Prove2me | Theorems.hex_92.hex_13.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_6_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_6_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T01:05:16.164611+00:00
-- url     : https://prove2.me/theorems/9213d318-d2c5-42e8-8ab2-40a0b64e14af
-- title:
--   Why24 Appendix ANF: source Coefficient triple 2 6 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 2 6 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part11.lean#L20-L22
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part11.lean#L20-L22

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_ff.hex_bb.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part11
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_6_9 :
    sourceTripleCoefficient 2 6 9 = cubicGateCoefficient 2 6 9 := by sorry
