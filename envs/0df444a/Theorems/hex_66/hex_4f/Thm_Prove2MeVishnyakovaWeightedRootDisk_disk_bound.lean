-- Prove2me | Theorems.hex_66.hex_4f.Thm_Prove2MeVishnyakovaWeightedRootDisk_disk_bound
-- name    : Prove2MeVishnyakovaWeightedRootDisk.disk_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:38:54.80149+00:00
-- url     : https://prove2.me/theorems/664f9d2e-4c96-50ae-a3c9-49c1cc390a42
-- title:
--   Uniform sharpened disk for every weight and degree
-- statement:
--   For n≥1 and β>0, let the monic transformed polynomial have arbitrary roots −aᵢ in [−1,0]. Every zero z of the corresponding inverse interpolation polynomial obeys |z+β/2|≤n−1+β/2. [Original source](https://arxiv.org/abs/2608.03723v1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/vishnyakova-root-radius/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/vishnyakova-root-radius/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/VishnyakovaRootRadius.lean)
-- source:
--   Vishnyakova, Polynomially Deformed Normalized Pochhammer Sequences Having Generating Functions With Only Real Non-positive Zeros, weighted open problem, and arXiv:2607.06207v1 Open Problem 6.2, https://arxiv.org/abs/2608.03723v1

import Definitions.hex_30.hex_d1.Def_Prove2MeVishnyakovaWeightedRootDisk

open Prove2MeVishnyakovaWeightedRootDisk

open scoped BigOperators

theorem Prove2MeVishnyakovaWeightedRootDisk.disk_bound (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 0 < b)
    (a : Fin n → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (z : ℂ) (hz : (interpolation b a).eval z = 0) :
    ‖z + (b : ℂ) / 2‖ ≤ (n : ℝ) - 1 + b / 2 := by sorry
