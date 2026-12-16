-- Prove2me | Theorems.hex_4c.hex_19.Thm_Prove2MeSteinerSailSupersaturation_monochromatic_sail_bound
-- name    : Prove2MeSteinerSailSupersaturation.monochromatic_sail_bound
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T04:00:24.208825+00:00
-- url     : https://prove2.me/theorems/4c1923a0-8807-5aa7-8fc6-af21c98117b1
-- title:
--   Quantitative all-orders monochromatic sail bound
-- statement:
--   Let n>1 and let L be the number of monochromatic sails in any two-coloring of the blocks of a Steiner triple system of order n. Then (294n−288)L≥n(n−1)[n(n−3)−81(n−1)]. [Original source](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steiner-triple-system-sail/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steiner-triple-system-sail/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/SteinerSailTheorems.lean)
-- source:
--   Granath, Gyárfás, Hardee, Watson and Wu, pp. 3 and 9, and Gyárfás Question 2.8, https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf

import Definitions.hex_c1.hex_6a.Def_Prove2MeSteinerSailSupersaturation

open Prove2MeSteinerSailSupersaturation

open scoped BigOperators

theorem Prove2MeSteinerSailSupersaturation.monochromatic_sail_bound (n : ℕ) (hn : 1 < n) (blocks : Finset (Finset (Fin n)))
    (h : SteinerSystem blocks) (color : Finset (Fin n) → Bool) :
    let N : ℤ := n
    (294*N-288) * (sailCount blocks color : ℤ) ≥ N*(N-1)*(N*(N-3)-81*(N-1)) := by sorry
