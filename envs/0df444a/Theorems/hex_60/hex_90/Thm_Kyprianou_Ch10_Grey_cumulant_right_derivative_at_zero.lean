-- Prove2me | Theorems.hex_60.hex_90.Thm_Kyprianou_Ch10_Grey_cumulant_right_derivative_at_zero
-- name    : Kyprianou.Ch10.Grey.cumulant_right_derivative_at_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:54:24.435419+00:00
-- url     : https://prove2.me/theorems/609088b5-f95b-5f44-bce8-b4ba929c6fbc
-- title:
--   The derivative of the actual branching cumulant at zero
-- statement:
--   Apply the integrating-factor squeeze with rates rho plus and minus epsilon on small intervals where the branching mechanism secants approach rho. Let epsilon decrease to zero for the exact slope.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.cumulant_right_derivative_at_zero (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hn : ∀ r : Time, 0 ≤ Mechanism.psi T r)
    (h0 : Mechanism.psi T 0 = 0) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun θ : Time => u t θ / (θ : ℝ)) (nhdsWithin (0 : Time) (Ioi 0))
      (nhds (Real.exp (-ρ*t))) := by sorry
