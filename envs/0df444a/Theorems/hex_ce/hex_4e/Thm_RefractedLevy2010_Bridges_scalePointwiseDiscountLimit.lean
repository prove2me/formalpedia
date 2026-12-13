-- Prove2me | Theorems.hex_ce.hex_4e.Thm_RefractedLevy2010_Bridges_scalePointwiseDiscountLimit
-- name    : RefractedLevy2010.Bridges.scalePointwiseDiscountLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:07:30.60427+00:00
-- url     : https://prove2.me/theorems/ce4e2b39-fa13-5e01-9bf6-f23b258f94a2
-- title:
--   Scale functions converge pointwise as discount varies
-- statement:
--   Use a common Laplace tail and monotone scale continuity from the transform constraints.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.scalePointwiseDiscountLimit (ψ : ℝ → ℝ) (q : ℝ) (qn : ℕ → ℝ)
    (hT : Tendsto qn atTop (𝓝 q))
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hW : IsScale ψ q W)
    (hWn : ∀ n, IsScale ψ (qn n) (Wn n))
    (s : ℝ) (hs : 0 ≤ s) (hTail : ∀ θ ≥ s, q < ψ θ)
    (hTailn : ∀ n : ℕ, ∀ θ ≥ s, qn n < ψ θ) :
    ∀ x > 0, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))  := by sorry
