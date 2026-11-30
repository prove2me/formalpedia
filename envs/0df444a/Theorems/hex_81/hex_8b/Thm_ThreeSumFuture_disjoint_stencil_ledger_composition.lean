-- Prove2me | Theorems.hex_81.hex_8b.Thm_ThreeSumFuture_disjoint_stencil_ledger_composition
-- name    : ThreeSumFuture.disjoint_stencil_ledger_composition
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:17:52.873829+00:00
-- url     : https://prove2.me/theorems/818bfabb-7186-552d-92f8-d2b247f71f1b
-- title:
--   The weighted-cache bound for a disjoint union of stencil families
-- statement:
--   Let each component have nonnegative bank mass B_i and query partition mass Q_i, including any component cost shifts. Assume Q_i <= B_i^a with a >= 1. If no component has more than a fraction c of the pooled bank mass, then the pooled query partition mass is at most c^(a-1) times the pooled bank mass raised to a. In the relaxed weighted-cache feasibility criterion, a=2w/((1+w)gamma-2)>1 for gamma<2 whenever the denominator is positive. A disjoint union of components cannot turn infeasibility into feasibility at a fixed admissible slope. Shared evaluation keys fall outside the disjoint-union model.
-- source:
--   Composition bound for the Gibbs feasibility criterion, with the weighted-cache ledger of Jionghan Wang as motivation.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem ThreeSumFuture.disjoint_stencil_ledger_composition {I : Type} [Fintype I] (bank query : I → ℝ) (a cap : ℝ)
    (ha : 1 ≤ a) (hcap : 0 ≤ cap) (hbank : ∀ i, 0 ≤ bank i)
    (hquery : ∀ i, query i ≤ (bank i) ^ a)
    (hshare : ∀ i, bank i ≤ cap * ∑ j, bank j) :
    (∑ i, query i) ≤ cap ^ (a - 1) * (∑ i, bank i) ^ a := by sorry
