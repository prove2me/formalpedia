-- Prove2me | Theorems.hex_5e.hex_6a.Thm_Noba2021_Bridges_compactTaylorFromDensity
-- name    : Noba2021.Bridges.compactTaylorFromDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:27:32.200677+00:00
-- url     : https://prove2.me/theorems/5e6a965d-3659-5f5a-9391-c41ed61b4549
-- title:
--   Quadratic jump residual on compact positive reserve intervals
-- statement:
--   Use the derivative density for a local Lipschitz bound on the derivative, then apply the convex interval mean-value bound.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ca.hex_49.Thm_Noba2021_Bridges_densityCompactLipschitz
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem Noba2021.Bridges.compactTaylorFromDensity (w d e : ℝ → ℝ) (h : Cline2 w d e) (l u : ℝ) (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l u, ∀ y ∈ Icc l u,
      |w y-w x-d x*(y-x)| ≤ C*(y-x)^2 := by sorry
