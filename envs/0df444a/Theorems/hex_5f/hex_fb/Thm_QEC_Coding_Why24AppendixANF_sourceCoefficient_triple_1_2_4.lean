-- Prove2me | Theorems.hex_5f.hex_fb.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_2_4
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:47:07.774166+00:00
-- url     : https://prove2.me/theorems/5ffb81bd-6125-4c7f-ae09-85ecd885b836
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 2 4
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 1 2 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part05.lean#L15-L17
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part05.lean#L15-L17

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part05
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_2_4 :
    sourceTripleCoefficient 1 2 4 = cubicGateCoefficient 1 2 4 := by sorry
