-- Prove2me | Theorems.hex_59.hex_96.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_3_6
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_3_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:30:55.207201+00:00
-- url     : https://prove2.me/theorems/59969059-e162-4b68-8f34-0129f8e39bc8
-- title:
--   Why24 Appendix ANF: source Coefficient pair 3 6
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 3 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartC.lean#L25-L27
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartC.lean#L25-L27

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_52.hex_7d.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartC
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_3_6 :
    sourcePairCoefficient 3 6 = quadraticGateCoefficient 3 6 := by sorry
