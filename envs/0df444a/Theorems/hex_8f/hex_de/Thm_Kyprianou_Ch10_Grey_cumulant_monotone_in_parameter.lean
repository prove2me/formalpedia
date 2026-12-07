-- Prove2me | Theorems.hex_8f.hex_de.Thm_Kyprianou_Ch10_Grey_cumulant_monotone_in_parameter
-- name    : Kyprianou.Ch10.Grey.cumulant_monotone_in_parameter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:48:47.856931+00:00
-- url     : https://prove2.me/theorems/8fdec0f1-741c-5b32-aa73-f19cad43a77b
-- title:
--   The actual cumulant increases in its Laplace parameter
-- statement:
--   Compare the ordered Laplace kernels and evaluate the resulting inequality at initial mass one. Strict monotonicity of the exponential then transfers the order to the actual cumulant.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.cumulant_monotone_in_parameter {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (t : Time) : Monotone (u (t : ℝ)) := by sorry
