-- Prove2me | Theorems.hex_a6.hex_79.Thm_Prove2MeCircularUpperHalfCirculants_uniform_circulant
-- name    : Prove2MeCircularUpperHalfCirculants.uniform_circulant
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:05.768792+00:00
-- url     : https://prove2.me/theorems/a679631b-eb15-5f53-881f-757d8a7ddf31
-- title:
--   The 4g-regular, 4g-connected circulant of index 4g+2/3
-- statement:
--   For g≥2, put n=6g+1 and join two vertices of Z/nZ when their difference is plus or minus one of 1 through 2g−2, 2g+1, or 3g. The graph is 4g-regular, is connected after deletion of fewer than 4g vertices, and has circular index 4g+2/3. [Original source](https://arxiv.org/html/2603.08822v1#S8) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-circulants/PROOF.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/circular-index-upper-half-circulants/FORMALIZATION.md)
-- source:
--   Mazák and Zrubák, Section 8, Problems 6 and 7, denominators three and four, https://arxiv.org/html/2603.08822v1#S8

import Definitions.hex_58.hex_97.Def_Prove2MeCircularUpperHalfCirculants

open Prove2MeCircularUpperHalfCirculants

open scoped BigOperators

theorem Prove2MeCircularUpperHalfCirculants.uniform_circulant (g : ℕ) (hg : 2 ≤ g) :
    let G := Cayley (6*g+1) (fun s => (1 ≤ s ∧ s ≤ 2*g-2) ∨ s=2*g+1 ∨ s=3*g)
    Regular G (4*g) ∧ Resilient G (4*g) ∧ circleIndex G = (4*g : ℝ)+2/3 := by sorry
