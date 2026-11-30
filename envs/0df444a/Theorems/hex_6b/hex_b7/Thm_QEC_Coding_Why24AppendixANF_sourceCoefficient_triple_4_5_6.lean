-- Prove2me | Theorems.hex_6b.hex_b7.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_4_5_6
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_4_5_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:08:30.169881+00:00
-- url     : https://prove2.me/theorems/6bb74790-477e-4792-894b-91af688aa845
-- title:
--   Why24 Appendix ANF: source Coefficient triple 4 5 6
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 4 5 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part14.lean#L10-L12
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part14.lean#L10-L12

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_18.hex_e3.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part14
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_4_5_6 :
    sourceTripleCoefficient 4 5 6 = cubicGateCoefficient 4 5 6 := by sorry
