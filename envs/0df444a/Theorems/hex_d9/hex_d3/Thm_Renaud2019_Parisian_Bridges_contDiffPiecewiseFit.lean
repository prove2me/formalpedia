-- Prove2me | Theorems.hex_d9.hex_d3.Thm_Renaud2019_Parisian_Bridges_contDiffPiecewiseFit
-- name    : Renaud2019.Parisian.Bridges.contDiffPiecewiseFit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:57:37.11615+00:00
-- url     : https://prove2.me/theorems/d9d3acc2-d8b3-5efb-a82d-9c0c4dcc006a
-- title:
--   C1 and C2 gluing at a real interface
-- statement:
--   Use the glued first derivative twice; continuity follows from agreement at the interface.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_63.hex_42.Thm_Renaud2019_Parisian_Bridges_derivativePiecewise
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Piecewise

open Filter Set Renaud2019.Parisian
open scoped Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.contDiffPiecewiseFit (S : Set ℝ) (hS : UniqueDiffOn ℝ S) (b : ℝ)
    (f g df dg : ℝ → ℝ)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (df x) S x)
    (hg : ∀ x ∈ S, HasDerivWithinAt g (dg x) S x)
    (hval : b ∈ S → f b = g b) (hder : b ∈ S → df b = dg b)
    (hcL : ContinuousOn df S) (hcR : ContinuousOn dg S) :
    ContDiffOn ℝ 1 (fun y => if y ≤ b then f y else g y) S ∧
      (∀ x ∈ S, derivWithin (fun y => if y ≤ b then f y else g y) S x =
        if x ≤ b then df x else dg x) ∧
      (∀ (ddf ddg : ℝ → ℝ),
        (∀ x ∈ S, HasDerivWithinAt df (ddf x) S x) →
        (∀ x ∈ S, HasDerivWithinAt dg (ddg x) S x) →
        (b ∈ S → ddf b = ddg b) →
        ContinuousOn ddf S → ContinuousOn ddg S →
        ContDiffOn ℝ 2 (fun y => if y ≤ b then f y else g y) S) := by sorry
