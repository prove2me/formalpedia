-- Prove2me | Theorems.hex_b8.hex_fb.Thm_Renaud2019_Parisian_Bridges_geometricRecordBound
-- name    : Renaud2019.Parisian.Bridges.geometricRecordBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:04.707529+00:00
-- url     : https://prove2.me/theorems/b8fb0e4c-f9bf-5e80-993a-301ad28efa38
-- title:
--   Geometric upper-record sum tends to the reciprocal root
-- statement:
--   Evaluate the geometric sum at each positive mesh, then pass to zero mesh by differentiating the exponential at zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter Set
open scoped ENNReal Topology

theorem Renaud2019.Parisian.Bridges.geometricRecordBound (φ : ℝ) (hφ : 0 < φ) (v : ℝ≥0∞)
    (h : ∀ s > 0, v ≤ ∑' k : ℕ, ENNReal.ofReal (s*Real.exp (-φ*((k : ℝ)*s)))) :
    v ≤ ENNReal.ofReal (1/φ) := by sorry
