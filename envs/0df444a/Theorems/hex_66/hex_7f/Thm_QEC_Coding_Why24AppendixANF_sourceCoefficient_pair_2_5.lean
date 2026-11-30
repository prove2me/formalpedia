-- Prove2me | Theorems.hex_66.hex_7f.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_2_5
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:28:44.121212+00:00
-- url     : https://prove2.me/theorems/667f6710-070e-4026-875a-87878e50a9d0
-- title:
--   Why24 Appendix ANF: source Coefficient pair 2 5
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 2 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartB.lean#L65-L67
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartB.lean#L65-L67

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_a7.hex_32.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartB
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_2_5 :
    sourcePairCoefficient 2 5 = quadraticGateCoefficient 2 5 := by sorry
