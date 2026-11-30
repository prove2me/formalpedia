-- Prove2me | Theorems.hex_70.hex_ee.Thm_QEC_Coding_PauliSymplectic_toQubitOperator_commute_of_commutes
-- name    : QEC.Coding.PauliSymplectic.toQubitOperator_commute_of_commutes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T12:19:13.405437+00:00
-- url     : https://prove2.me/theorems/70eebb8d-ae24-4b4e-a731-8537fd94b853
-- title:
--   Pauli Symplectic: to Qubit Operator commute of commutes
-- statement:
--   Binary symplectic commutation implies concrete commutation of the interpreted
--   finite qubit-register Pauli operators.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1114-L1117
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/Stabilizer/PauliSemantics.lean#L1114-L1117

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

theorem QEC.Coding.PauliSymplectic.toQubitOperator_commute_of_commutes (P Q : Binary ι) (h : Commutes P Q) :
    toQubitOperator P * toQubitOperator Q = toQubitOperator Q * toQubitOperator P := by sorry
