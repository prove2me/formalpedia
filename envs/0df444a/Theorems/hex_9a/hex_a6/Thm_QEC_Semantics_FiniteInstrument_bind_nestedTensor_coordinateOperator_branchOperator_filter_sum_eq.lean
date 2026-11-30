-- Prove2me | Theorems.hex_9a.hex_a6.Thm_QEC_Semantics_FiniteInstrument_bind_nestedTensor_coordinateOperator_branchOperator_filter_sum_eq
-- name    : QEC.Semantics.FiniteInstrument.bind_nestedTensor_coordinateOperator_branchOperator_filter_sum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:23:10.561951+00:00
-- url     : https://prove2.me/theorems/9aa602bd-b170-4fe9-8a70-0a52e678f45f
-- title:
--   Finite Instrument: bind nested Tensor coordinate Operator branch Operator filter sum eq
-- statement:
--   A selected nested leaf of a sequential filtered event depends only on the
--   selected unnormalized predecessor event operator and the local filtered base
--   stage at that leaf.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Instruments/Sequential/NestedFilteredMarginalBranchOperator.lean#L145-L248
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Instruments/Sequential/NestedFilteredMarginalBranchOperator.lean#L145-L248

import Definitions.hex_1a.hex_62.Def_QEC_Semantics_Instruments_Branches_BranchOperatorLinear
import Definitions.hex_ab.hex_2b.Def_QEC_Semantics_Instruments_NestedTensor_FilteredMarginalBranchOperator
import Definitions.hex_6d.hex_81.Def_QEC_Semantics_Instruments_Sequential_FilteredBranchOperator
import Definitions.hex_a3.hex_64.Def_QEC_Semantics_Instruments_Sequential_NestedFilteredMarginalBranchOperator
set_option autoImplicit false
universe u v w x y
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators
noncomputable section
open QEC.Semantics.FiniteInstrument
variable {kappa : Type v} [Fintype kappa]
variable {Omega : Type w} [Fintype Omega]
variable {kappaTwo : Type x} [Fintype kappaTwo]
variable {Xi : Type y} [Fintype Xi]
variable {H K L : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
variable [NormedAddCommGroup L] [InnerProductSpace Complex L] [FiniteQuantumSystem L]

theorem QEC.Semantics.FiniteInstrument.bind_nestedTensor_coordinateOperator_branchOperator_filter_sum_eq
    (branches depth : Nat)
    (I : FiniteInstrument kappa Omega H
      (nestedTensorCarrier K branches depth))
    (J : FiniteInstrument kappaTwo Xi K L) (hJ : J.kraus.Complete)
    (firstPredicate : Omega -> Prop) [DecidablePred firstPredicate]
    (secondPredicate : Xi -> Prop) [DecidablePred secondPredicate]
    (path : nestedTensorPath branches depth)
    (A : Operator H) :
    nestedTensorCoordinateOperator L branches depth path
        (∑ outcome : Sigma fun _ : Omega => nestedTensorHistory Xi branches depth,
          if firstPredicate outcome.1 ∧
              secondPredicate
                (nestedTensorHistoryAt Xi branches depth outcome.2 path) then
            (I.bind (fun _ => nestedTensorPower J branches depth)).branchOperator
              outcome A
          else 0) =
      ∑ localOutcome : Xi,
        if secondPredicate localOutcome then
          J.branchOperator localOutcome
            (nestedTensorCoordinateOperator K branches depth path
              (∑ firstOutcome : Omega,
                if firstPredicate firstOutcome then
                  I.branchOperator firstOutcome A
                else 0))
        else 0 := by sorry
