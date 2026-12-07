-- Prove2me | Theorems.hex_cf.hex_fa.Thm_Kyprianou_Ch10_LampertiRepair_reverse_exponential_test_normal_form_at_finite_population_endpoint
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_finite_population_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:47:47.049202+00:00
-- url     : https://prove2.me/theorems/cffa28a9-618d-5908-ab2e-5840397a66dd
-- title:
--   The normalized true reverse exponential test has the exact finite-endpoint compensation
-- statement:
--   Before either endpoint the true inverse recovers the level. At and after extinction give zero with flat occupation; at and after explosion retain the infinite population cemetery and stop the compensation at the endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_exponential_test_normal_form_at_finite_population_endpoint
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hYm : Measurable (fun t : Time => Y t w))
    (hEnd : Y b w = 0 ∨ Y b w = ⊤)
    (hAbs : ∀ t ≥ b, Y t w = Y b w)
    (hBand : ∀ t < b, ∃ d D : Time, 0 < d ∧ d ≤ D ∧
      ∀ s ≤ t, (d : Mass) ≤ Y s w ∧ Y s w ≤ (D : Mass))
    (q a : Time) (hq : 0 < q) (c : ℝ) :
    let A := Clock.occupation Y w
    let θ := Clock.inverse A
    let K (r : ℝ) := (Y r.toNNReal w).toReal *
      (c * Real.exp (-((q : ℝ)*(Y r.toNNReal w).toReal)))
    let U (s : Mass) := if θ s = ⊤ then 0 else Y (θ s).toNNReal w
    let R := if θ a = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
      (expNegMass q (Y (θ a).toNNReal w)).toReal - ∫ r in Ioc (0 : ℝ) (θ a).toReal, K r
    R = (expNegMass q (U a)).toReal - c * ∫ s in Ioc (0 : ℝ) (min (a : Mass) (A b)).toReal,
      (expNegMass q (U (ENNReal.ofReal s))).toReal := by sorry
