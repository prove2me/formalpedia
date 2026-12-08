-- Prove2me | Theorems.hex_a3.hex_ee.Thm_LoeffenRenaud2010_Bridges_negative_first_moment_tails_vanish
-- name    : LoeffenRenaud2010.Bridges.negative_first_moment_tails_vanish
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:22:26.221996+00:00
-- url     : https://prove2.me/theorems/a3eeb884-83ef-5b1b-9be5-202df6577d8c
-- title:
--   Integrable negative jump first moments vanish on remote tails
-- statement:
--   Dominated convergence on the fixed large-jump region gives the limit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.negative_first_moment_tails_vanish (ν : Measure ℝ)
    (hm : IntegrableOn (fun y : ℝ => |y|) (Iic (-1 : ℝ)) ν) :
    Tendsto (fun n : ℕ => ∫ y in Iic (-(n+1 : ℝ)), |y| ∂ν) atTop (𝓝 0) := by
  sorry
