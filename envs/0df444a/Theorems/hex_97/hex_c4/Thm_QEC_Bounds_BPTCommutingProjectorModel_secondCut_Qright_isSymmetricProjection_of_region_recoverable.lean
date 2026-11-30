-- Prove2me | Theorems.hex_97.hex_c4.Thm_QEC_Bounds_BPTCommutingProjectorModel_secondCut_Qright_isSymmetricProjection_of_region_recoverable
-- name    : QEC.Bounds.BPTCommutingProjectorModel.secondCut_Qright_isSymmetricProjection_of_region_recoverable
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-05T15:07:53.397908+00:00
-- url     : https://prove2.me/theorems/97c44c1c-e437-41bf-b3b6-ad6faa6b5ad8
-- title:
--   BPTCommuting Projector Model: second Cut Qright is Symmetric Projection of region recoverable
-- statement:
--   The residual second-cut factor `Pi_B''bar(M)` is an actual orthogonal
--   projection once the hM-forced `Pi_AB'` rank-one block has been substituted.
--   This is the residual code projector used immediately in the two-cut
--   no-cloning closure.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/ScalarCompression/RightProjection.lean#L93-L139
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/ScalarCompression/RightProjection.lean#L93-L139

import Definitions.hex_3b.hex_f4.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_LeftRankOneBlock
import Definitions.hex_43.hex_53.Def_QEC_Bounds_BPTDisentangling_ScalarCompression_RightProjection
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 4000000

theorem QEC.Bounds.BPTCommutingProjectorModel.secondCut_Qright_isSymmetricProjection_of_region_recoverable
    (M : BPTCommutingProjectorModel L kappa) (region : Finset L.Site)
    (hcode : M.codeSpace.carrier ≠ ⊥)
    (hM : M.RegionErasureRecoverable region)
    (component : isotypicComponents
      (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region))
    {n : Nat} [NeZero n]
    (W : Submodule (leftInteractionAlgebra (M.fourFactorProjectorABLocal region))
      (M.fourFactorB region)) :
    let A := M.fourFactorA region
    let H := component.1.restrictScalars Complex
    let W0 := W.restrictScalars Complex
    let N := isotypicLiftedMultiplicity.{0} n
    let CD := Semantics.CompositeSystem (M.fourFactorC region) (M.fourFactorD region)
    let J := tensorTripleSubtypeEmbedding (A := A) (C := CD) H
    let Rcompressed : Semantics.Operator (Semantics.CompositeSystem
        (Semantics.CompositeSystem A H) CD) :=
      (LinearMap.adjoint J).comp ((M.secondCutCodeLift region).comp J)
    ∀ (U : Semantics.UnitaryTransport H (Semantics.CompositeSystem W0 N)),
      let T := isotypicSectorBlockTransportLeft A H W0 N CD U
      ∀
      (Pleft : Semantics.Operator (Semantics.CompositeSystem A W0))
      (Qright : Semantics.Operator (Semantics.CompositeSystem N CD)),
      M.secondCutCodeLift region * M.secondCutSectorLift region component =
          M.secondCutCodeLift region →
      (unitaryLTensor A U).conjOperator
          (overlapProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) component) =
          rightTensorExtensionAfterLeft A W0 N Pleft →
      (unitaryRTensor U CD).conjOperator
          (overlapRightProjectorOnIsotypicComponent
            (M.fourFactorProjectorABLocal region) (M.secondCutProjectorBbarM region) component) =
          leftTensorExtensionBeforeRight W0 N CD Qright →
      LinearMap.IsSymmetricProjection Qright := by sorry
