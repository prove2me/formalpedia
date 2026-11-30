-- Prove2me | Theorems.hex_9e.hex_2b.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_triple_0_1_6
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:37:21.289162+00:00
-- url     : https://prove2.me/theorems/9e2b1c7b-4453-46ef-9216-e61639ed98f8
-- title:
--   Why24 Appendix ANF: source Coefficient triple 0 1 6
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient triple 0 1 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part00.lean#L30-L32
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Cubic/Part00.lean#L30-L32

import Definitions.hex_fb.hex_68.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Probe
import Definitions.hex_70.hex_47.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Cubic_Part00
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_triple_0_1_6 :
    sourceTripleCoefficient 0 1 6 = cubicGateCoefficient 0 1 6 := by sorry
