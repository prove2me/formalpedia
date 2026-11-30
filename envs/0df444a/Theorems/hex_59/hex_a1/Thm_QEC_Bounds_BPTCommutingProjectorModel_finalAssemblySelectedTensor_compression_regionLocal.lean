-- Prove2me | Theorems.hex_59.hex_a1.Thm_QEC_Bounds_BPTCommutingProjectorModel_finalAssemblySelectedTensor_compression_regionLocal
-- name    : QEC.Bounds.BPTCommutingProjectorModel.finalAssemblySelectedTensor_compression_regionLocal
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-19T06:41:12.956779+00:00
-- url     : https://prove2.me/theorems/59a179df-f2e3-4230-8d68-7f5967f727fa
-- title:
--   BPTCommuting Projector Model: final Assembly Selected Tensor compression region Local
-- statement:
--   The BPTCommuting Projector Model construction uses the final Assembly Selected Tensor compression region Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Assembly/SelectedTensorCompression.lean#L27-L82
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Assembly/SelectedTensorCompression.lean#L27-L82

import Definitions.hex_f7.hex_12.Def_QEC_Bounds_BPTSeparatedUnion_Assembly_Intertwining
import Definitions.hex_be.hex_80.Def_QEC_Bounds_BPTSeparatedUnion_Transport_SelectedTensorBridge
import Definitions.hex_70.hex_ec.Def_QEC_Bounds_BPTSeparatedUnion_Assembly_SelectedTensorCompression
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000

noncomputable def QEC.Bounds.BPTCommutingProjectorModel.finalAssemblySelectedTensor_compression_regionLocal
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (bcomponent : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    (ccomponent : isotypicComponents
      (leftInteractionAlgebra (M.firstCutProjectorMC region))
      (M.fourFactorC region))
    {nB nC : Nat} [NeZero nB] [NeZero nC]
    (WB : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    (WC : Submodule (leftInteractionAlgebra (M.firstCutProjectorMC region))
      (M.fourFactorC region))
    (UB : Semantics.UnitaryTransport (bcomponent.1.restrictScalars Complex)
      (Semantics.CompositeSystem (WB.restrictScalars Complex)
        (isotypicLiftedMultiplicity.{0} nB)))
    (UC : Semantics.UnitaryTransport (ccomponent.1.restrictScalars Complex)
      (Semantics.CompositeSystem (WC.restrictScalars Complex)
        (isotypicLiftedMultiplicity.{0} nC)))
    (A : Semantics.Operator (M.regionSubsystem region).selectedSystem) :
    let S := Semantics.CompositeSystem (M.fourFactorA region) (WB.restrictScalars Complex)
    let N := isotypicLiftedMultiplicity.{0} nB
    let X := WC.restrictScalars Complex
    let D := Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nC)
      (M.fourFactorD region)
    let eSel := (M.activeSelectedEmbedding region bcomponent WB UB).toLinearMap
    let eComp := (M.activeComplementEmbedding region ccomponent WC UC).toLinearMap
    let H := Semantics.CompositeSystem S N
    let K := Semantics.CompositeSystem X D
    let R := M.regionSubsystem region
    let A0 : Semantics.Operator H :=
      (LinearMap.adjoint eSel).comp (A.comp eSel)
    ∀ (J : Semantics.CompositeSystem H K →ₗ[Complex] R.factorizedSystem),
      J = TensorProduct.map eSel eComp →
      (LinearMap.adjoint J).comp
          ((R.registerFactorization.conjOperator (R.extendLocalToRegister A)).comp J) =
        TensorProduct.map A0 (1 : Semantics.Operator K) := by sorry
