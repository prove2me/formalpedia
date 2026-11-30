-- Prove2me | Theorems.hex_73.hex_61.Thm_QEC_Distillation_Why24WeightedTriorthogonalCSS_WeightedTriorthogonalMatrix_cosetKet_apply
-- name    : QEC.Distillation.Why24WeightedTriorthogonalCSS.WeightedTriorthogonalMatrix.cosetKet_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T14:07:52.729615+00:00
-- url     : https://prove2.me/theorems/7361ceac-1ffe-46bb-81c6-290212c24f35
-- title:
--   Weighted Triorthogonal Matrix: coset Ket apply
-- statement:
--   Every coset summand has the declared uniform amplitude.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/ConstantOverheadProtocol/WeightedTriorthogonalCSS.lean#L623-L639
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/ConstantOverheadProtocol/WeightedTriorthogonalCSS.lean#L623-L639

import Definitions.hex_05.hex_6a.Def_QEC_Coding_HypergraphProduct_Distance
import Definitions.hex_5e.hex_00.Def_QEC_Coding_QuditQubitConversion_U7Gate
import Definitions.hex_4c.hex_b5.Def_QEC_Distillation_MultiplicativeQuditProtocol_Phase
import Definitions.hex_89.hex_be.Def_QEC_Distillation_MultiplicativeQuditProtocol_Register
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_e3.hex_e7.Def_QEC_Distillation_ConstantOverheadProtocol_WeightedTriorthogonalCSS
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Why24WeightedTriorthogonalCSS
open QEC.Coding QEC.Semantics
open scoped BigOperators
open QEC.Distillation.Why24WeightedTriorthogonalCSS.WeightedTriorthogonalMatrix
variable {Logical Stabilizer Site : Type}
variable [Fintype Logical] [DecidableEq Logical]
variable [Fintype Stabilizer] [DecidableEq Stabilizer]
variable [Fintype Site] [DecidableEq Site]

theorem QEC.Distillation.Why24WeightedTriorthogonalCSS.WeightedTriorthogonalMatrix.cosetKet_apply
    (R : WeightedTriorthogonalMatrix Logical Stabilizer Site)
    (u : Logical → F1024) (h : R.StabilizerCarrier) :
    inner Complex (registerBasisKet (R.cosetLabel u h)) (R.cosetKet u) =
      R.cosetNormalization := by sorry
