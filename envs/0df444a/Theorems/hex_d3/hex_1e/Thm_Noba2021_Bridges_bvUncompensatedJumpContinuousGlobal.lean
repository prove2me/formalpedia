-- Prove2me | Theorems.hex_d3.hex_1e.Thm_Noba2021_Bridges_bvUncompensatedJumpContinuousGlobal
-- name    : Noba2021.Bridges.bvUncompensatedJumpContinuousGlobal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:19.27023+00:00
-- url     : https://prove2.me/theorems/d31e0b13-8c38-55cb-864b-95bca06acc1c
-- title:
--   The bounded-variation uncompensated jump term is continuous globally
-- statement:
--   Use the uniform Lipschitz-times-absolute-jump dominator even at zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.bvUncompensatedJumpContinuousGlobal (ν : Measure ℝ) (hν : Integrable (fun z : ℝ => |z|) ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) :
    Continuous (fun x => ∫ z,w (x+z)-w x ∂ν) := by sorry
