-- Prove2me | Theorems.hex_c1.hex_39.Thm_RefractedLevy2010_Bridges_scalePointwiseFromExponentLimit
-- name    : RefractedLevy2010.Bridges.scalePointwiseFromExponentLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:26:05.233414+00:00
-- url     : https://prove2.me/theorems/c1395f25-fde0-5cfe-8c36-3cb03804e832
-- title:
--   Convergent exponents yield pointwise convergence of nonnegative scales
-- statement:
--   On a common transform tail, the scale transforms converge. Reuse the monotone Laplace moment argument from the affine-penalty dividend mission.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.scalePointwiseFromExponentLimit (ψ : ℝ → ℝ) (ψn : ℕ → ℝ → ℝ) (q : ℝ)
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hW : IsScale ψ q W)
    (hWn : ∀ n, IsScale (ψn n) q (Wn n))
    (s : ℝ) (hs : 0 ≤ s)
    (hTail : ∀ θ ≥ s, q < ψ θ)
    (N : ℕ) (hTailn : ∀ n ≥ N, ∀ θ ≥ s, q < ψn n θ)
    (hT : ∀ θ ≥ s, Tendsto (fun n => ψn n θ) atTop (𝓝 (ψ θ))) :
    ∀ x > 0, Tendsto (fun n => Wn n x) atTop (𝓝 (W x))  := by sorry
