-- Prove2me | Theorems.hex_79.hex_32.Thm_QEC_Bounds_BPTCommutingProjectorModel_rightInteractionCoefficient_leftTensorExtensionBeforeRight
-- name    : QEC.Bounds.BPTCommutingProjectorModel.rightInteractionCoefficient_leftTensorExtensionBeforeRight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T13:24:02.739081+00:00
-- url     : https://prove2.me/theorems/7932fe4a-ebdc-4f8e-880f-7e6c25efe322
-- title:
--   BPTCommuting Projector Model: right Interaction Coefficient left Tensor Extension Before Right
-- statement:
--   The right coefficients of `1_W tensor T` are `1_W tensor` the right coefficients of `T`.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/InteractionAlgebra.lean#L1808-L1856
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Bounds/BPTDisentangling/InteractionAlgebra.lean#L1808-L1856

import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Definitions.hex_8f.hex_5b.Def_QEC_Semantics_ErrorCorrection_QuditNoInformation
import Definitions.hex_f5.hex_96.Def_QEC_Semantics_ErrorCorrection_ReferenceDecoupling
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Definitions.hex_61.hex_39.Def_QEC_Bounds_BPTDisentangling_InteractionAlgebra
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]

theorem QEC.Bounds.BPTCommutingProjectorModel.rightInteractionCoefficient_leftTensorExtensionBeforeRight
    (W N C : Type u)
    [NormedAddCommGroup W] [InnerProductSpace Complex W] [Semantics.FiniteQuantumSystem W]
    [NormedAddCommGroup N] [InnerProductSpace Complex N] [Semantics.FiniteQuantumSystem N]
    [NormedAddCommGroup C] [InnerProductSpace Complex C] [Semantics.FiniteQuantumSystem C]
    (T : Semantics.Operator (Semantics.CompositeSystem N C)) (c c' : C) :
    rightInteractionCoefficient (leftTensorExtensionBeforeRight W N C T) c c' =
      TensorProduct.map (1 : Semantics.Operator W)
        (rightInteractionCoefficient T c c') := by sorry
