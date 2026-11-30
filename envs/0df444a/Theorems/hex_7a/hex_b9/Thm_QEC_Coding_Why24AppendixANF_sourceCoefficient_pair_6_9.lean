-- Prove2me | Theorems.hex_7a.hex_b9.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_6_9
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_6_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:34:44.820985+00:00
-- url     : https://prove2.me/theorems/7ab93713-0405-422e-a198-aef80e402ad0
-- title:
--   Why24 Appendix ANF: source Coefficient pair 6 9
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 6 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartD.lean#L45-L47
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartD.lean#L45-L47

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_8b.hex_b1.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartD
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_6_9 :
    sourcePairCoefficient 6 9 = quadraticGateCoefficient 6 9 := by sorry
