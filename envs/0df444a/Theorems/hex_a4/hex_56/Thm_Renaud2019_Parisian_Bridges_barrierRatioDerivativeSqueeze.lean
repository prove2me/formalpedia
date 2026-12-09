-- Prove2me | Theorems.hex_a4.hex_56.Thm_Renaud2019_Parisian_Bridges_barrierRatioDerivativeSqueeze
-- name    : Renaud2019.Parisian.Bridges.barrierRatioDerivativeSqueeze
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:26.142142+00:00
-- url     : https://prove2.me/theorems/a4565705-9c82-5187-b92c-703348af0086
-- title:
--   Identify the diagonal barrier cash from two mesh bounds
-- statement:
--   Both geometric mesh bounds converge to the ratio of the scale value to its positive derivative.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Two local geometric-mesh bounds identify the discounted cash at the
barrier by the ordinary derivative of its second scale function. -/

theorem Renaud2019.Parisian.Bridges.barrierRatioDerivativeSqueeze (Z : ℝ → ℝ) (b g : ℝ) (hb : 0 < b) (hg : 0 < g)
    (hD : HasDerivAt Z g b) (v : ℝ≥0∞)
    (h : ∀ s ∈ Ioo (0 : ℝ) b, Z (b-s) < Z b → Z b < Z (b+s) →
      ENNReal.ofReal (s*Z (b-s)/(Z b-Z (b-s))) ≤ v ∧
      v ≤ ENNReal.ofReal (s*Z (b+s)/(Z (b+s)-Z b))) :
    v = ENNReal.ofReal (Z b/g) := by sorry
