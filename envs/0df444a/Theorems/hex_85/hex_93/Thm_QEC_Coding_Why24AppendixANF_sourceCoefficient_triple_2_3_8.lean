-- Prove2me | Theorems.hex_85.hex_93.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_2_3_8
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_3_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:54:58.071489+00:00
-- url     : https://prove2.me/theorems/8593b77f-a17b-4256-a04c-2e0fbfff0815
-- title:
--   Why24 Appendix ANF: source Coefficient triple 2 3 8
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 2 3 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part09.lean#L30-L32
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part09.lean#L30-L32

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_c9.hex_ec.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part09
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_2_3_8 :
    sourceTripleCoefficient 2 3 8 = cubicGateCoefficient 2 3 8 := by sorry
