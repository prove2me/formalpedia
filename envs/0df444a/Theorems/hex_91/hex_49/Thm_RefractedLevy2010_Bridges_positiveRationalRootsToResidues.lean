-- Prove2me | Theorems.hex_91.hex_49.Thm_RefractedLevy2010_Bridges_positiveRationalRootsToResidues
-- name    : RefractedLevy2010.Bridges.positiveRationalRootsToResidues
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:36.946144+00:00
-- url     : https://prove2.me/theorems/91499c69-b959-5d7d-aed3-e1eefc61577e
-- title:
--   Positive rational roots give exact inverse-slope partial fractions
-- statement:
--   Positive rational roots give exact inverse-slope partial fractions.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter Polynomial Finset
open scoped BigOperators Polynomial Topology
noncomputable section

theorem RefractedLevy2010.Bridges.positiveRationalRootsToResidues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b θ : ι → ℝ) (hθ : Function.Injective θ) (i₀ : ι) (ha₀ : a i₀ = 0)
    (c q : ℝ) (hc : c ≠ 0) (ψ : ℝ → ℝ)
    (hForm : ∀ t, (∀ j,t ≠ a j) → ψ t-q = t*(c-∑ j,b j/(t-a j)))
    (hRoot : ∀ i, (∀ j,θ i ≠ a j) ∧ ψ (θ i)=q ∧ DifferentiableAt ℝ ψ (θ i))
    (t : ℝ) (ht : ∀ j,t ≠ a j) (ht' : ∀ i,t ≠ θ i) :
    (ψ t-q)⁻¹ = ∑ i,(deriv ψ (θ i))⁻¹/(t-θ i)  := by sorry
