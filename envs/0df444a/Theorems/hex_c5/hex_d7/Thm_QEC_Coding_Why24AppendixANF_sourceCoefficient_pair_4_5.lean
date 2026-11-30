-- Prove2me | Theorems.hex_c5.hex_d7.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_4_5
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:31:02.015564+00:00
-- url     : https://prove2.me/theorems/c5d7d953-6902-4033-a243-92d1b39c30c7
-- title:
--   Why24 Appendix ANF: source Coefficient pair 4 5
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 4 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartC.lean#L45-L47
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartC.lean#L45-L47

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_4_5 :
    sourcePairCoefficient 4 5 = quadraticGateCoefficient 4 5 := by sorry
