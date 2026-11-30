-- Prove2me | Theorems.hex_c0.hex_55.Thm_QEC_Coding_Why24AppendixANF_sourceCoefficient_pair_0_1
-- name    : QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T11:26:16.971058+00:00
-- url     : https://prove2.me/theorems/c0557077-8189-48f6-b1eb-994ee3508ffb
-- title:
--   Why24 Appendix ANF: source Coefficient pair 0 1
-- statement:
--   The Why24 Appendix ANF construction uses the source Coefficient pair 0 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartA.lean#L15-L17
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuditQubitConversion/AppendixANF/Quadratic/PartA.lean#L15-L17

import Definitions.hex_98.hex_87.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_Data
import Definitions.hex_11.hex_fa.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Quadratic_PartA
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
set_option maxRecDepth 2048

theorem QEC.Coding.Why24AppendixANF.sourceCoefficient_pair_0_1 :
    sourcePairCoefficient 0 1 = quadraticGateCoefficient 0 1 := by sorry
