-- Prove2me | Theorems.hex_5e.hex_6b.Thm_MindUpload_WiringControls_twoSidedMarginalControl_readoutInvariant_iff
-- name    : MindUpload.WiringControls.twoSidedMarginalControl_readoutInvariant_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T08:42:38.142484+00:00
-- url     : https://prove2.me/theorems/5e6b60a8-f337-520f-b8e6-4f05fdb4d8d8
-- title:
--   When do two-sided wiring controls leave a linear readout invariant?
-- statement:
--   A nonnegative connection table has rows indexed by source cells and columns indexed by target cells. A rewiring control fixes the total outgoing and incoming weight of each cell. Let $c_{ij}$ be the coefficient of the $i,j$ connection in a fixed linear readout. Characterize exactly when the readout has identical values for all pairs of nonnegative connection tables with the same row sums and the same column sums. Prove that this occurs if and only if every coefficient has the form $c_{ij}=u_i+v_j$ for some source and target coefficients. Equivalently, a readout sensitive to a degree-preserving change must have a nonzero rectangular contrast. This is a guarantee about the linear readout across all allowed marginal totals; it does not claim that any particular sparse baseline supports every swap, and it is not a nonlinear neural model.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace MindUpload.WiringControls

theorem twoSidedMarginalControl_readoutInvariant_iff
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (i₀ : I) (j₀ : J) (c : I → J → ℝ) :
    (∀ A B : I → J → ℝ,
      (∀ i j, 0 ≤ A i j) → (∀ i j, 0 ≤ B i j) →
      (∀ i, (∑ j, A i j) = (∑ j, B i j)) →
      (∀ j, (∑ i, A i j) = (∑ i, B i j)) →
      (∑ i, ∑ j, c i j * A i j) = (∑ i, ∑ j, c i j * B i j)) ↔
    (∃ u : I → ℝ, ∃ v : J → ℝ, ∀ i j, c i j = u i + v j) := by sorry
end MindUpload.WiringControls
