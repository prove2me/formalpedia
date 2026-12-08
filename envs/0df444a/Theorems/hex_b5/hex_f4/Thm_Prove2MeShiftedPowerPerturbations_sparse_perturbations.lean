-- Prove2me | Theorems.hex_b5.hex_f4.Thm_Prove2MeShiftedPowerPerturbations_sparse_perturbations
-- name    : Prove2MeShiftedPowerPerturbations.sparse_perturbations
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T07:39:04.584773+00:00
-- url     : https://prove2.me/theorems/b5f489f4-f2d5-5914-bede-57067af6deed
-- title:
--   Sparse perturbations of all nonzero shifted powers
-- statement:
--   Let k ≥ 2 and let c be a nonzero integer. If a set of positive integers differs from the positive values of mᵏ+c, for positive m, by o(N^(1/k)) elements up to N, every finite modification of it within the positive integers is indecomposable as a product of two sets of positive integers each with at least two distinct elements. [Original source](https://math.unideb.hu/sites/default/files/inline-files/poly3_revised.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hajdu-sarkozy-shifted-power-perturbations/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/hajdu-sarkozy-shifted-power-perturbations/LEAN_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HajduSarkozy.lean)
-- source:
--   Hajdu and Sárközy, On multiplicative decompositions of polynomial sequences III, Conjecture 1.2 and Definition 1.6, https://math.unideb.hu/sites/default/files/inline-files/poly3_revised.pdf

import Definitions.hex_81.hex_ad.Def_Prove2MeShiftedPowerPerturbations

open Prove2MeShiftedPowerPerturbations

open scoped BigOperators

theorem Prove2MeShiftedPowerPerturbations.sparse_perturbations (k : ℕ) (hk : 2 ≤ k) (c : ℤ) (hc : c ≠ 0) (R : Set ℕ)
    (hR : Positive R)
    (sparse : Filter.Tendsto
      (fun N : ℕ => (countThrough ((R \ shiftedPowers k c) ∪ (shiftedPowers k c \ R)) N : ℝ) /
        (N : ℝ) ^ (1 / (k : ℝ))) Filter.atTop (nhds 0)) :
    TotallyPrimitive R := by sorry
