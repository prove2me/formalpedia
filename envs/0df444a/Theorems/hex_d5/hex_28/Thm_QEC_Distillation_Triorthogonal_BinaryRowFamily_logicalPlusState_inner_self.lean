-- Prove2me | Theorems.hex_d5.hex_28.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalPlusState_inner_self
-- name    : QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalPlusState_inner_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T12:12:31.084432+00:00
-- url     : https://prove2.me/theorems/d5289528-6298-4b8e-9abe-d643c87f04f1
-- title:
--   Binary Row Family: logical Plus State inner self
-- statement:
--   The declared logical equal superposition has unit norm.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/CSS.lean#L1163-L1184
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/CSS.lean#L1163-L1184

import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_1d.hex_ba.Def_QEC_Distillation_Universality_OneQubitPhase
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open Coding Semantics
open Coding.PauliSymplectic
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe uR uM uI
universe u v w
variable {OddRow : Type u} {EvenRow : Type v} {Col : Type w}
variable [Fintype OddRow] [Fintype EvenRow] [Fintype Col]
variable [DecidableEq OddRow] [DecidableEq EvenRow] [DecidableEq Col]
open QEC.Distillation.Triorthogonal.BinaryRowFamily
attribute [-instance] Fintype.ofFinite

theorem QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalPlusState_inner_self
    (Index : Type u) [Fintype Index] [DecidableEq Index] :
    @inner Complex (Qubit.QubitRegister Index)
        (PiLp.innerProductSpace fun _ : Qubit.Bitstring Index => Complex).toInner
        (logicalPlusState Index) (logicalPlusState Index) = 1 := by sorry
