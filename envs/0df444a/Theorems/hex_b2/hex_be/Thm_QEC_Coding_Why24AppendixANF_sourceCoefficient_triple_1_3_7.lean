-- Prove2me | Theorems.hex_b2.hex_be.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_1_3_7
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_3_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:47:38.075612+00:00
-- url     : https://prove2.me/theorems/b2be811e-b357-46f6-8902-826e8006f17d
-- title:
--   Why24 Appendix ANF: source Coefficient triple 1 3 7
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 1 3 7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part06.lean#L25-L27
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part06.lean#L25-L27

import Definitions.hex_e2.hex_86.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Data
import Definitions.hex_a9.hex_09.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part06
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_1_3_7 :
    sourceTripleCoefficient 1 3 7 = cubicGateCoefficient 1 3 7 := by sorry
