-- Prove2me | Theorems.hex_be.hex_5a.Thm_QEC_Coding_PauliSymplectic_support_binaryMul_subset
-- name    : QEC.Coding.PauliSymplectic.support_binaryMul_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:19:47.244478+00:00
-- url     : https://prove2.me/theorems/be5ac302-5d34-4747-97e6-4cf333509f63
-- title:
--   Pauli Symplectic: support binary Mul subset
-- statement:
--   The Pauli Symplectic construction uses the support binary Mul subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L647-L666
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L647-L666

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open Classical
open scoped BigOperators
universe u w
open QEC.Coding.PauliSymplectic
variable {ι : Type u} [Fintype ι]
variable [DecidableEq ι]

theorem QEC.Coding.PauliSymplectic.support_binaryMul_subset (P Q : Binary ι) :
    support (binaryMul P Q) ⊆ support P ∪ support Q := by sorry
