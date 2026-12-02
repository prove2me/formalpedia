-- Prove2me | Theorems.hex_7f.hex_73.Thm_HaarUnitaryCLM_continuous_tensorMap_right
-- name    : HaarUnitaryCLM.continuous_tensorMap_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:42.88816+00:00
-- url     : https://prove2.me/theorems/7f7385df-b3d5-5981-998f-47a7464c75f6
-- title:
--   Haar Unitary CLM: continuous tensor Map right
-- statement:
--   The Haar Unitary CLM construction uses the continuous tensor Map right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L162-L167
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L162-L167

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
omit [Nontrivial ℋ₁] [Nontrivial ℋ₂]

theorem HaarUnitaryCLM.continuous_tensorMap_right (A : ℋ₁ →L[ℂ] ℋ₁) :
    Continuous (fun B : ℋ₂ →L[ℂ] ℋ₂ => tensorMap A B) := by sorry
