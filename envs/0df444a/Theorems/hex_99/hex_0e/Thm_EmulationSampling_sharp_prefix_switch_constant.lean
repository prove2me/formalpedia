-- Prove2me | Theorems.hex_99.hex_0e.Thm_EmulationSampling_sharp_prefix_switch_constant
-- name    : EmulationSampling.sharp_prefix_switch_constant
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T00:11:07.430159+00:00
-- url     : https://prove2.me/theorems/990eb5cb-1f69-512c-983f-a31f929a1b94
-- title:
--   The sharp prefix-discrepancy constant for a Boolean readout on ordered bins
-- statement:
--   Fix k+1 ordered bins and a Boolean mask. Consider every real residual vector of total sum zero whose k proper inclusive prefix sums have absolute value at most one. For any real C, the mask's selected sum has absolute value at most C for every such vector if and only if C is at least the number of changes of the mask between adjacent bins. This asks for the best constant even when the mask is fixed beforehand. A constant mask or a grid with a single bin has zero changes.
-- source:
--   Finite signed-vector exercise motivated by the variation-discrepancy relation in C. Aistleitner and J. Dick, Functions of bounded variation, signed measures, and a general Koksma–Hlawka inequality (2015), Theorem 1, https://doi.org/10.4064/aa167-2-4 . The exact constant for a fixed Boolean mask follows from discrete summation by parts and a matching choice of prefix residuals.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationSampling
theorem sharp_prefix_switch_constant (k : Nat) (takeBin : Fin (k + 1) → Bool) (C : ℝ) :
    let switches := (Finset.univ.filter
      (fun j : Fin k => takeBin j.castSucc ≠ takeBin j.succ)).card
    (∀ residual : Fin (k + 1) → ℝ, (∑ i, residual i) = 0 →
      (∀ j : Fin k, |∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => i ≤ j.castSucc),
        residual i| ≤ 1) →
      |∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => takeBin i = true),
        residual i| ≤ C) ↔ (switches : ℝ) ≤ C := by sorry
end EmulationSampling
