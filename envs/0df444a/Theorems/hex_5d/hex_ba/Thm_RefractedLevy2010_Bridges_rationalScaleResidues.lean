-- Prove2me | Theorems.hex_5d.hex_ba.Thm_RefractedLevy2010_Bridges_rationalScaleResidues
-- name    : RefractedLevy2010.Bridges.rationalScaleResidues
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:42:32.50913+00:00
-- url     : https://prove2.me/theorems/5dba4823-6869-5562-8c00-30da06c6e8db
-- title:
--   Rational Laplace residues equal the inverse slopes at roots
-- statement:
--   Rational Laplace residues equal the inverse slopes at roots.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter Polynomial
open scoped Polynomial BigOperators Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rationalScaleResidues {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (θ : ι → ℝ) (hθ : Function.Injective θ) (a : κ → ℝ) (c q : ℝ) (hc : c ≠ 0)
    (P Q : ℝ[X]) (ψ : ℝ → ℝ)
    (hP : P.degree < (Fintype.card ι : WithBot ℕ))
    (hQ : Q = C c * Lagrange.nodal Finset.univ θ)
    (hOff : ∀ t, (∀ j,t ≠ a j) → Q.eval t=P.eval t*(ψ t-q))
    (hN : ∀ t, (∀ j,t ≠ a j) → P.eval t ≠ 0)
    (hRoot : ∀ i, (∀ j,θ i ≠ a j) ∧ ψ (θ i)=q ∧ DifferentiableAt ℝ ψ (θ i))
    (t : ℝ) (ht : ∀ j,t ≠ a j) (ht' : ∀ i,t ≠ θ i) :
    (ψ t-q)⁻¹ = ∑ i,(deriv ψ (θ i))⁻¹/(t-θ i)  := by sorry
