-- Prove2me | Theorems.hex_6a.hex_ef.Thm_NullConeDiagonal_two_basis_orderings_opposite_traces
-- name    : NullConeDiagonal.two_basis_orderings_opposite_traces
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:51:58.854242+00:00
-- url     : https://prove2.me/theorems/6aef4590-c8ce-4d8d-98b7-606831a45aa1
-- title:
--   Opposite partial traces for two orderings of the same diagonal insertion
-- statement:
--   A diagonal insertion has value 1 on one countable family and −1/2 on the other, with identity weight. Blocks containing one positive and $r-1$ negative entries for $r\ge4$ give partial traces tending to minus infinity. Blocks containing two positive entries and one negative entry give partial traces tending to plus infinity. Both families are increasing and exhaust the same basis.
-- source:
--   Myo Oo (dharmakirti), Testing Five Equations in the 400M-Token Quantum Gravity Preprint, Test 5. The finite cuts represent complete blocks in each displayed ordering. https://medium.com/@dharmakirti/testing-five-equations-in-the-400m-token-quantum-gravity-preprint-d98c32b238d1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

open Finset Filter
open scoped Topology

theorem NullConeDiagonal.two_basis_orderings_opposite_traces (r : ℕ) (hr : 4 ≤ r) :
    let cut := fun (a b n : ℕ) => (range (a * n)).disjSum (range (b * n))
    let trace := fun (P : Finset (ℕ ⊕ ℕ)) =>
      ∑ i ∈ P, Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 / 2 : ℝ)) i
    Monotone (cut 1 (r - 1)) ∧ Monotone (cut 2 1) ∧
      (∀ i, ∃ N, ∀ n ≥ N, i ∈ cut 1 (r - 1) n ∧ i ∈ cut 2 1 n) ∧
      (∀ n, trace (cut 1 (r - 1) n) = ((3 - (r : ℝ)) / 2) * n ∧
            trace (cut 2 1 n) = (3 / 2 : ℝ) * n) ∧
      Tendsto (fun n => trace (cut 1 (r - 1) n)) atTop atBot ∧
      Tendsto (fun n => trace (cut 2 1 n)) atTop atTop := by sorry
