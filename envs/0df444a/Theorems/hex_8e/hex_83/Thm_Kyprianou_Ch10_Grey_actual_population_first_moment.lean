-- Prove2me | Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
-- name    : Kyprianou.Ch10.Grey.actual_population_first_moment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:56:19.36778+00:00
-- url     : https://prove2.me/theorems/8e838de8-4bf3-599e-9a5b-98cc553b1e0d
-- title:
--   The actual non-supercritical branching population has the exponential first moment
-- statement:
--   Conservativeness gives finite states at each time. The slope of the cumulant at the origin passes through the actual Laplace transform, yielding integrability and expectation x times exp of minus rho times time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.actual_population_first_moment {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x t : Time) (hx : 0 < x) :
    Integrable (fun w => (Y.process t w).toReal) (Y.law x) ∧
      (∫ w, (Y.process t w).toReal ∂Y.law x) = (x : ℝ) * Real.exp (-ρ * (t : ℝ)) := by sorry
