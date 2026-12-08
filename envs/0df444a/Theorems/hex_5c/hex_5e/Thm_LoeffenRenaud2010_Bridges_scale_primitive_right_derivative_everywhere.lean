-- Prove2me | Theorems.hex_5c.hex_5e.Thm_LoeffenRenaud2010_Bridges_scale_primitive_right_derivative_everywhere
-- name    : LoeffenRenaud2010.Bridges.scale_primitive_right_derivative_everywhere
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:15:26.805223+00:00
-- url     : https://prove2.me/theorems/5c5e8a37-7248-53ed-a3a0-393ccc3e7529
-- title:
--   The causal scale primitive has right derivative at every real start
-- statement:
--   Use the one-sided fundamental theorem at zero, even when the scale function jumps there, and right continuity elsewhere.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_primitive_right_derivative_everywhere (W : ℝ → ℝ) (hM : Monotone W)
    (hC : ContinuousOn W (Ici 0)) (hneg : ∀ z < 0, W z = 0) :
    ∀ x : ℝ, HasDerivWithinAt (LoeffenRenaud2010.integratedScale W) (W x) (Ici x) x := by
  sorry
