-- Prove2me | Theorems.hex_a3.hex_97.Thm_quintupleRectangleMarkLIntegralV1
-- name    : quintupleRectangleMarkLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:47:14.536667+00:00
-- url     : https://prove2.me/theorems/a397217e-3ce9-5234-b211-d6d57c338a37
-- title:
--   Integrating the quintuple rectangle in the jump mark
-- statement:
--   Integrating the quintuple-law rectangle indicator over the jump mark evaluates the Lévy measure of marks translated by the undershoot, without any integrability or finite-measure hypothesis.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem quintupleRectangleMarkLIntegralV1
    (Pi : Measure ℝ) (t g : NNReal) (x high left : ℝ)
    (At As : Set NNReal) (Au Av Ay : Set ℝ) (hu : MeasurableSet Au) :
    let d := high - left
    let v := x - high + d
    (∫⁻ z : ℝ, if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < z - v ∧ z - v ∈ Au then (1 : ENNReal) else 0 ∂Pi) =
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
        (x - high) ∈ Ay ∧ v ∈ Av then Pi {z | 0 < z - v ∧ z - v ∈ Au} else 0 := by sorry
