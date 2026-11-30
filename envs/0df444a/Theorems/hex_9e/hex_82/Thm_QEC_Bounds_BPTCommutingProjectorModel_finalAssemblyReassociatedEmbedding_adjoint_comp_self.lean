-- Prove2me | Theorems.hex_9e.hex_82.Thm_QEC_Bounds_BPTCommutingProjectorModel_finalAssemblyReassociatedEmbedding_adjoint_comp_self
-- name    : QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyReassociatedEmbedding_adjoint_comp_self
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-19T07:07:50.6342+00:00
-- url     : https://prove2.me/theorems/9e82c8c0-f5d6-4d50-a244-592a00909377
-- title:
--   BPTCommuting Projector Model: final Assembly Reassociated Embedding adjoint comp self
-- statement:
--   The BPTCommuting Projector Model construction uses the final Assembly Reassociated Embedding adjoint comp self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Assembly/Isometry.lean#L26-L69
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTSeparatedUnion/Assembly/Isometry.lean#L26-L69

import Definitions.hex_03.hex_11.Def_QEC_Bounds_BPTSeparatedUnion_Assembly_LeftCompression
import Definitions.hex_28.hex_c1.Def_QEC_Bounds_BPTSeparatedUnion_Transport_IsometryRealization
import Definitions.hex_28.hex_34.Def_QEC_Bounds_BPTSeparatedUnion_Assembly_Isometry
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
set_option maxHeartbeats 500000

noncomputable def QEC.Bounds.BPTCommutingProjectorModel.finalAssemblyReassociatedEmbedding_adjoint_comp_self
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
        (isotypicLiftedMultiplicity.{0} nC))) :
    let S := Semantics.CompositeSystem (M.fourFactorA region) (WB.restrictScalars Complex)
    let N := isotypicLiftedMultiplicity.{0} nB
    let X := WC.restrictScalars Complex
    let D := Semantics.CompositeSystem (isotypicLiftedMultiplicity.{0} nC)
      (M.fourFactorD region)
    let E := M.finalAssemblyOutputEmbedding region bcomponent ccomponent WB WC UB UC
    let O := tensorAssociatorUnitary (Semantics.CompositeSystem S N) X D
    let Enew := E.comp O.toLinearEquiv.toLinearMap
    (LinearMap.adjoint Enew).comp Enew =
      (1 : Semantics.Operator
        (Semantics.CompositeSystem (Semantics.CompositeSystem (Semantics.CompositeSystem S N) X) D)) := by sorry
