-- Prove2me | Theorems.hex_60.hex_e7.Thm_Kyprianou_Ch10_Grey_small_state_transition_bound
-- name    : Kyprianou.Ch10.Grey.small_state_transition_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:58:04.562164+00:00
-- url     : https://prove2.me/theorems/60e79e1d-3093-5f36-a245-39f4c1ae8ac0
-- title:
--   Lévy branching Laplace kernels bound recovery from small population
-- statement:
--   The complement of the unit Laplace kernel is bounded below on positive macroscopic mass. Its integral is bounded above by the true cumulant times the initial mass.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.small_state_transition_bound {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (u : ℝ → Time → ℝ) (hL : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (x t δ : Time) (hu : 0 ≤ u (t : ℝ) 1) :
    ENNReal.ofReal (1 - Real.exp (-(δ : ℝ))) *
      transition Y t x (Ici (δ : Mass)) ≤ ENNReal.ofReal (u (t : ℝ) 1 * (x : ℝ)) := by sorry
