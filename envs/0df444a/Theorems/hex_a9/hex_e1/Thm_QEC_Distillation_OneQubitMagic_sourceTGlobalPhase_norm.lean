-- Prove2me | Theorems.hex_a9.hex_e1.Thm_QEC_Distillation_OneQubitMagic_sourceTGlobalPhase_norm
-- name    : QEC.Distillation.OneQubitMagic.sourceTGlobalPhase_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T15:02:58.919578+00:00
-- url     : https://prove2.me/theorems/a9e1a48c-a744-4b26-be4e-4021174a554e
-- title:
--   One Qubit Magic: source TGlobal Phase norm
-- statement:
--   The displayed global phase has unit norm, so it is physically inessential.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/TResourcePhase.lean#L617-L620
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Universality/TResourcePhase.lean#L617-L620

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

theorem QEC.Distillation.OneQubitMagic.sourceTGlobalPhase_norm : ‖sourceTGlobalPhase‖ = 1 := by sorry
