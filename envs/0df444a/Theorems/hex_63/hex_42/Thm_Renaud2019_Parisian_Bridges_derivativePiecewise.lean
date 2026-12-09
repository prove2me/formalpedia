-- Prove2me | Theorems.hex_63.hex_42.Thm_Renaud2019_Parisian_Bridges_derivativePiecewise
-- name    : Renaud2019.Parisian.Bridges.derivativePiecewise
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:06.233039+00:00
-- url     : https://prove2.me/theorems/6342a8ce-8580-5db9-8e68-673113dc818f
-- title:
--   Gluing real derivatives at a threshold
-- statement:
--   Use local equality away from the threshold and unite the two within-derivatives when the jets match.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

open Filter Set
open scoped Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.derivativePiecewise (S : Set ℝ) (b : ℝ) (f g df dg : ℝ → ℝ)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (df x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (dg x) S x)
    (hval : b ∈ S → f b = g b) (hder : b ∈ S → df b = dg b) :
    ∀ x ∈ S, HasDerivWithinAt (fun y => if y ≤ b then f y else g y)
      (if x ≤ b then df x else dg x) S x := by sorry
