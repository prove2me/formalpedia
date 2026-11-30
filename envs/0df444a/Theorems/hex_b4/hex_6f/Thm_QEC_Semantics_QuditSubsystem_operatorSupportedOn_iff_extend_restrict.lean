-- Prove2me | Theorems.hex_b4.hex_6f.Thm_QEC_Semantics_QuditSubsystem_operatorSupportedOn_iff_extend_restrict
-- name    : QEC.Semantics.QuditSubsystem.operatorSupportedOn_iff_extend_restrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:46:09.888992+00:00
-- url     : https://prove2.me/theorems/b46f585f-bfeb-4b24-bc0a-36384f01852b
-- title:
--   Qudit Subsystem: operator Supported On iff extend restrict
-- statement:
--   Restriction reconstructs exactly the selected-supported factored operators.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/QuditSubsystem.lean#L397-L404
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/QuditSubsystem.lean#L397-L404

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Semantics.QuditSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {q : ι → Nat}

theorem QEC.Semantics.QuditSubsystem.operatorSupportedOn_iff_extend_restrict (S : QuditSubsystem q) (hq : ∀ i, 0 < q i)
    (A : Operator S.factorizedSystem) :
    S.OperatorSupportedOn A ↔ S.extendLocal (S.restrictLocal hq A) = A := by sorry
