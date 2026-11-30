-- Prove2me | Theorems.hex_8f.hex_1b.Thm_QEC_Coding_f256SelectorFunctional_apply
-- name    : QEC.Coding.f256SelectorFunctional_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T10:11:08.227192+00:00
-- url     : https://prove2.me/theorems/8f1b1b3b-10c7-4b59-923a-fa7bbf4ad831
-- title:
--   Coding: f256 Selector Functional apply
-- statement:
--   Evaluation of the composed binary functional.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteFieldMultiplication/Selector.lean#L22-L23
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteFieldMultiplication/Selector.lean#L22-L23

import Definitions.hex_c6.hex_a3.Def_QEC_Coding_FiniteFieldMultiplication_MultiplicationEmbedding
import Definitions.hex_c8.hex_56.Def_QEC_Coding_FiniteFieldMultiplication_ReverseEmbedding
import Definitions.hex_e7.hex_8d.Def_QEC_Coding_FiniteFieldMultiplication_Selector
set_option autoImplicit false
open QEC QEC.Coding

theorem QEC.Coding.f256SelectorFunctional_apply (v : Fin 512 → ZMod 2) :
    f256SelectorFunctional v = f256RMFEpsi (f256MFEPsi v) := by sorry
