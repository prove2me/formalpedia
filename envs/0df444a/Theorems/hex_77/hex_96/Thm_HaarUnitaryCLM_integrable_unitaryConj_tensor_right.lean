-- Prove2me | Theorems.hex_77.hex_96.Thm_HaarUnitaryCLM_integrable_unitaryConj_tensor_right
-- name    : HaarUnitaryCLM.integrable_unitaryConj_tensor_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:44:50.468848+00:00
-- url     : https://prove2.me/theorems/77961b4a-dfb3-5ddb-bb68-fd49c0fbfc39
-- title:
--   Haar Unitary CLM: integrable unitary Conj tensor right
-- statement:
--   Second-factor tensor conjugation is Haar-integrable.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L187-L194
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L187-L194

import Mathlib.Algebra.Central.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d4.hex_ed.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction_IntegralJensen
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
set_option autoImplicit true
open QuantumState QuantumChannel TensorCFC
open MeasureTheory MeasureTheory.Measure
open GeneralizedPerspectiveFunction
open scoped ComplexOrder TensorProduct
open HaarUnitaryCLM
universe u
variable {ℋ₁ : Type u} {ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable [Nontrivial ℋ₁] [Nontrivial ℋ₂]
omit [Nontrivial ℋ₁]

theorem HaarUnitaryCLM.integrable_unitaryConj_tensor_right
    (X : B (ℋ₁ ⊗[ℂ] ℋ₂)) :
    Integrable (fun u : unitary (B ℋ₂) =>
      tensorMap (1 : B ℋ₁) (u : B ℋ₂) * X *
        tensorMap (1 : B ℋ₁) (star (u : B ℋ₂)))
      (haarUnitary ℋ₂) := by sorry
