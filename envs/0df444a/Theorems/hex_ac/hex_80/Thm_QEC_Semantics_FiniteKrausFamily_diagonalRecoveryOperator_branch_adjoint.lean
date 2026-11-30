-- Prove2me | Theorems.hex_ac.hex_80.Thm_QEC_Semantics_FiniteKrausFamily_diagonalRecoveryOperator_branch_adjoint
-- name    : QEC.Semantics.FiniteKrausFamily.diagonalRecoveryOperator_branch_adjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:17:08.581292+00:00
-- url     : https://prove2.me/theorems/ac800a9c-0b1b-4666-85bd-9b44ad573505
-- title:
--   Finite Kraus Family: diagonal Recovery Operator branch adjoint
-- statement:
--   The Finite Kraus Family construction uses the diagonal Recovery Operator branch adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/KLRecovery.lean#L957-L993
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/ErrorCorrection/KLRecovery.lean#L957-L993

import Definitions.hex_f9.hex_e0.Def_QEC_Semantics_Channels_KrausKnillLaflamme
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
set_option autoImplicit false
universe u v w
open QEC
open QEC.Semantics
open scoped BigOperators ComplexOrder
noncomputable section
open QEC.Semantics.FiniteKrausFamily
variable {ι : Type v} [Fintype ι]
variable {κ : Type w} [Fintype κ]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
variable [DecidableEq ι]

theorem QEC.Semantics.FiniteKrausFamily.diagonalRecoveryOperator_branch_adjoint
    {F : FiniteKrausFamily ι H H} {C : QuantumCode H} {lambda : ι → ℝ}
    (hlambda_nonneg : ∀ i : ι, 0 ≤ lambda i)
    (hKL : IndexedKnillLaflammeProjectorConditionWithScalar F C
      (fun i j : ι => Matrix.diagonal (fun k : ι => (lambda k : Complex)) i j))
    (a i : ι) :
    (C.projector.comp (LinearMap.adjoint (F.operator i))).comp
        (LinearMap.adjoint (diagonalRecoveryOperator C F lambda a)) =
      if a = i then (Real.sqrt (lambda a) : Complex) • C.projector else 0 := by sorry
