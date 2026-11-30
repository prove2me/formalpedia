-- Prove2me | Theorems.hex_69.hex_e7.Thm_NullConeGravity_signed_cycle_limit_of_matched_reflected_cap
-- name    : NullConeGravity.signed_cycle_limit_of_matched_reflected_cap
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:21:47.658368+00:00
-- url     : https://prove2.me/theorems/69e7a549-3f5a-41eb-b41b-9a2176acc911
-- title:
--   Signed complete-cycle limit from a matched reflected cap
-- statement:
--   Let a directly specified reflected cap be a vector $\psi$ of finite norm. Suppose the fixed-label reflected columns are mutually orthogonal, their overlaps with $\psi$ equal their squared norms, and their closed span contains $\psi$. Let a finite selection of complete cycles collect all the labels in those cycles. The squared error of its summed column vector equals the direct squared norm of the cap minus the sum of squared column norms. The summed vectors converge to $\psi$ as cycles are included by inclusion, and every bounded insertion on this common Hilbert space recovers the uncut quadratic amplitude.
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (5.31), (5.37a) and (5.38), Figures 29–30. https://arxiv.org/html/2611.34924v1#S5.E38

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open Filter Set
open scoped InnerProductSpace Topology BigOperators

theorem NullConeGravity.signed_cycle_limit_of_matched_reflected_cap {ι Cycle H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (owner : ι → Cycle) (cut : Finset Cycle → Finset ι)
    (members : ∀ P i, i ∈ cut P ↔ owner i ∈ P)
    (column : ι → H) (ψ : H) (X : H →L[ℂ] H)
    (orth : ∀ i j, i ≠ j → ⟪column i, column j⟫_ℂ = 0)
    (matched : ∀ i, ⟪column i, ψ⟫_ℂ = ⟪column i, column i⟫_ℂ)
    (complete_at_cap : ψ ∈ closure (↑(Submodule.span ℂ (range column)) : Set H)) :
    let cap := fun P => ∑ i ∈ cut P, column i
    (∀ P, ‖ψ - cap P‖ ^ 2 = ‖ψ‖ ^ 2 - ∑ i ∈ cut P, ‖column i‖ ^ 2) ∧
    Tendsto cap atTop (𝓝 ψ) ∧
    Tendsto (fun P => (⟪cap P, X (cap P)⟫_ℂ).re) atTop (𝓝 ((⟪ψ, X ψ⟫_ℂ).re)) := by sorry
