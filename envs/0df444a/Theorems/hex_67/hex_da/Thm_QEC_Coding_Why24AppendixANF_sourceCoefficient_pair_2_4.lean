-- Prove2me | Theorems.hex_67.hex_da.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_2_4
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:28:47.011954+00:00
-- url     : https://prove2.me/theorems/67da0417-e896-49d7-95f3-3b38e7623a25
-- title:
--   Why24 Appendix ANF: source Coefficient pair 2 4
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 2 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartB.lean#L60-L62
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartB.lean#L60-L62

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_4 :
    sourcePairCoefficient 2 4 = quadraticGateCoefficient 2 4 := by sorry
