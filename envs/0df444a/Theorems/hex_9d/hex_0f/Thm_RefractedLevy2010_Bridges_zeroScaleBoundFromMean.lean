-- Prove2me | Theorems.hex_9d.hex_0f.Thm_RefractedLevy2010_Bridges_zeroScaleBoundFromMean
-- name    : RefractedLevy2010.Bridges.zeroScaleBoundFromMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:44:55.923498+00:00
-- url     : https://prove2.me/theorems/9d0f753d-e893-58de-96d2-e2662d2a1d40
-- title:
--   Bound the undiscounted scale by the inverse mean
-- statement:
--   Compare its increasing Laplace transform tail with the small-parameter asymptotic induced by the positive mean.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.zeroScaleBoundFromMean (ψ W : ℝ → ℝ) (m b : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (hS : Tendsto (fun θ : ℝ => ψ θ/θ) (𝓝[>] 0) (𝓝 m))
    (hψ : ∀ θ > 0, 0 < ψ θ) (hW : IsScale ψ 0 W) :
    W b ≤ m⁻¹  := by sorry
