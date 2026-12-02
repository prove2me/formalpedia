-- Prove2me | Theorems.hex_c3.hex_e0.Thm_HaarUnitaryCLM_integrable_unitaryConj
-- name    : HaarUnitaryCLM.integrable_unitaryConj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:41:41.049535+00:00
-- url     : https://prove2.me/theorems/c3e0324c-bac3-5f19-aad7-da7dcece6ab1
-- title:
--   Haar Unitary CLM: integrable unitary Conj
-- statement:
--   Unitary conjugation is Bochner-integrable for normalized Haar measure.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L107-L112
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/HaarUnitaryMeasureCore.lean#L107-L112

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
variable {ℋ : Type u} [Qudit ℋ]

theorem HaarUnitaryCLM.integrable_unitaryConj [Nontrivial ℋ] (X : B ℋ) :
    Integrable (fun u : unitary (B ℋ) =>
      (u : B ℋ) * X * star (u : B ℋ))
      (haarUnitary ℋ) := by sorry
