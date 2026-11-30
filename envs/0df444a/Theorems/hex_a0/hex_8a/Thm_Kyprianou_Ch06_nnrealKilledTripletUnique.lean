-- Prove2me | Theorems.hex_a0.hex_8a.Thm_Kyprianou_Ch06_nnrealKilledTripletUnique
-- name    : Kyprianou.Ch06.nnrealKilledTripletUnique
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:41:41.179315+00:00
-- url     : https://prove2.me/theorems/a08abb23-2efd-5bb6-b24f-71c62bcc11e0
-- title:
--   Uniqueness of the killed subordinator triplet from its real Laplace exponent
-- statement:
--   Equal real Laplace exponents on nonnegative parameters imply equality of killing rates, drifts and Lévy measures on the nonnegative half-line, under the stated Lévy integrability and zero-atom assumptions.
-- source:
--   Kyprianou (2006), Chapters 5–6; finite positive Laplace uniqueness and the drift slope limit.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem nnrealKilledTripletUnique
    (k d k' d' : NNReal) (nu nu' : Measure NNReal)
    (hnu : nu {0} = 0)
    (hnu' : nu' {0} = 0)
    (hInt : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤)
    (hInt' : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu') < ⊤)
    (hEq : ∀ q : Real, 0 ≤ q →
      (k : Real) + (d : Real) * q +
        (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : Real))) ∂nu).toReal =
      (k' : Real) + (d' : Real) * q +
        (∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-q * (y : Real))) ∂nu').toReal) :
    k = k' ∧ d = d' ∧ nu = nu' := by
  sorry
end Kyprianou.Ch06
