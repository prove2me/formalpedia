-- Prove2me | Theorems.hex_b4.hex_d0.Thm_QEC_Distillation_OneQubitMagic_sourceTAttempt_accepted_branch_normalized
-- name    : QEC.Distillation.OneQubitMagic.sourceTAttempt_accepted_branch_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T15:00:45.139063+00:00
-- url     : https://prove2.me/theorems/b4d0ee82-800d-4a06-bb73-4eec931b35f1
-- title:
--   One Qubit Magic: source TAttempt accepted branch normalized
-- statement:
--   The One Qubit Magic construction uses the source TAttempt accepted branch normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/TResourcePhase.lean#L673-L675
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/TResourcePhase.lean#L673-L675

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_5a.hex_13.Def_QEC_Distillation_Core_MagicStateProtocol
import Definitions.hex_c2.hex_bd.Def_QEC_Distillation_TwoQubitOperations_Core
import Definitions.hex_72.hex_db.Def_QEC_Distillation_Universality_TResourcePhase
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
open TwoQubit
open scoped InnerProductSpace TensorProduct

theorem QEC.Distillation.OneQubitMagic.sourceTAttempt_accepted_branch_normalized :
    LinearMap.trace Complex TwoQubitSpace sourceTAttempt.acceptedBranch.toOperator = 1 := by sorry
