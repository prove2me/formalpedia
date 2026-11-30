-- Prove2me | Theorems.hex_bd.hex_a0.Thm_QEC_Semantics_QuditSubsystem_operator_eq_sum_rankOne_matrix_basis
-- name    : QEC.Semantics.QuditSubsystem.operator_eq_sum_rankOne_matrix_basis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:50:01.689612+00:00
-- url     : https://prove2.me/theorems/bda0b71b-80e5-445c-b7fb-364cc4352b55
-- title:
--   Qudit Subsystem: operator eq sum rank One matrix basis
-- statement:
--   Expand a finite-dimensional operator in the matrix units of an orthonormal basis.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/QuditNoInformation.lean#L421-L447
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/QuditNoInformation.lean#L421-L447

import Definitions.hex_13.hex_64.Def_QEC_Semantics_ErrorCorrection_QuditReplacement
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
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

theorem QEC.Semantics.QuditSubsystem.operator_eq_sum_rankOne_matrix_basis {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
    {κ : Type v} [Fintype κ] (b : OrthonormalBasis κ Complex H)
    (A : Operator H) :
    A = ∑ i : κ, ∑ j : κ, inner Complex (b j) (A (b i)) •
      (InnerProductSpace.rankOne Complex (b j) (b i)).toLinearMap := by sorry
