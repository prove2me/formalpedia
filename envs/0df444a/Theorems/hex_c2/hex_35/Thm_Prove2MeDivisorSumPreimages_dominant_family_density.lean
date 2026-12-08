-- Prove2me | Theorems.hex_c2.hex_35.Thm_Prove2MeDivisorSumPreimages_dominant_family_density
-- name    : Prove2MeDivisorSumPreimages.dominant_family_density
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:32:15.09258+00:00
-- url     : https://prove2.me/theorems/c2359f61-eb2f-5c6e-bf4e-46f0f02f6686
-- title:
--   Natural density of the two dominant primes
-- statement:
--   The family n=pqℓ with p,q prime, p>qℓ and q>ℓ has natural density (log 2)^2. [Original source](https://math.dartmouth.edu/~carlp/iterate.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/erdos-granville-pomerance-spiro/PROOF.md)
-- source:
--   Erdős–Granville–Pomerance–Spiro, Conjecture 4, and Erdős Problem 955, https://math.dartmouth.edu/~carlp/iterate.pdf

import Definitions.hex_70.hex_d1.Def_Prove2MeDivisorSumPreimages

open Prove2MeDivisorSumPreimages

open scoped BigOperators

theorem Prove2MeDivisorSumPreimages.dominant_family_density :
    Density {n | Dominant n} ((Real.log 2)^2) := by sorry
