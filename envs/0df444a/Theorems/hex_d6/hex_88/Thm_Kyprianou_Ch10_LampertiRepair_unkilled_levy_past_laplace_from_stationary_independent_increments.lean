-- Prove2me | Theorems.hex_d6.hex_88.Thm_Kyprianou_Ch10_LampertiRepair_unkilled_levy_past_laplace_from_stationary_independent_increments
-- name    : Kyprianou.Ch10.LampertiRepair.unkilled_levy_past_laplace_from_stationary_independent_increments
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:22:53.857249+00:00
-- url     : https://prove2.me/theorems/d6882a12-3de5-523a-8915-b742fd46580a
-- title:
--   Stationary independent increments give the tested Lévy Laplace identity
-- statement:
--   Pull back an arbitrary earlier path event. Factor its weighted test using independent increments and use stationarity of the increment law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.unkilled_levy_past_laplace_from_stationary_independent_increments {Ω : Type} [MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : ℝ) (s d q : Time) (c : ℝ)
    (B : Set ({r : Time // r ≤ s} → ℝ)) (hB : MeasurableSet B)
    (hExp : (∫ w, Real.exp (-((q : ℝ) * X.path d w)) ∂X.law 0) = c) :
    let A := {w : Ω | (fun r : {r : Time // r ≤ s} => X.path r.1 w) ∈ B}
    (∫ w in A, Real.exp (-((q : ℝ) * X.path (s+d) w)) ∂X.law x) =
      c * ∫ w in A, Real.exp (-((q : ℝ) * X.path s w)) ∂X.law x := by sorry
