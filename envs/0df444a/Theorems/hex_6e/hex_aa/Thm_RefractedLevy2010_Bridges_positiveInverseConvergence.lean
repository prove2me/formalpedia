-- Prove2me | Theorems.hex_6e.hex_aa.Thm_RefractedLevy2010_Bridges_positiveInverseConvergence
-- name    : RefractedLevy2010.Bridges.positiveInverseConvergence
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:25:57.122103+00:00
-- url     : https://prove2.me/theorems/6eaa9de1-8a0c-53ee-8ecc-c259e470cb3e
-- title:
--   Convergence of positive inverse levels identifies the exponent
-- statement:
--   Lower and upper positive inverse levels bracket a fixed positive height. Their convergence transfers the same bounds to the approximating exponents.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
open Filter Set
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.positiveInverseConvergence (ψ : ℝ → ℝ) (ψn : ℕ → ℝ → ℝ)
    (r : ℝ → ℝ) (rn : ℕ → ℝ → ℝ)
    (hR : ∀ q : ℝ, 0 < q → 0 ≤ r q ∧ ψ (r q) = q)
    (hCut : ∀ q θ : ℝ, 0 < q → 0 ≤ θ → (q < ψ θ ↔ r q < θ))
    (hCutn : ∀ n q θ, 0 < q → 0 ≤ θ → (q < ψn n θ ↔ rn n q < θ))
    (hConv : ∀ q : ℝ, 0 < q → Tendsto (fun n => rn n q) atTop (𝓝 (r q)))
    (θ : ℝ) (hθ : 0 ≤ θ) (hψ : 0 < ψ θ) :
    Tendsto (fun n => ψn n θ) atTop (𝓝 (ψ θ))  := by sorry
