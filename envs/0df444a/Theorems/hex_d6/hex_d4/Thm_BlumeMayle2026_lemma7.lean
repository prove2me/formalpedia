-- Prove2me | Theorems.hex_d6.hex_d4.Thm_BlumeMayle2026_lemma7
-- name    : BlumeMayle2026.lemma7
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:29:17.779706+00:00
-- url     : https://prove2.me/theorems/d6d4ef05-c225-52ed-af5b-d9b3237d2e3d
-- title:
--   Lemma 7: $8\mid h$ once one side has three odd prime factors
-- statement:
--   If $h>0$, $n$ and $n+h$ are squarefree and satisfy (1), each has at least two odd prime factors, and one has at least three, then $8\mid h$.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Lemma 7

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem lemma7 (n h : ℕ) (hh : 0 < h) (hn : Squarefree n) (hnh : Squarefree (n + h))
    (hj : Jump n h) (h2n : 2 ≤ numOddPrimeFactors n) (h2nh : 2 ≤ numOddPrimeFactors (n + h))
    (h3 : 3 ≤ numOddPrimeFactors n ∨ 3 ≤ numOddPrimeFactors (n + h)) : 8 ∣ h := by sorry

end BlumeMayle2026
