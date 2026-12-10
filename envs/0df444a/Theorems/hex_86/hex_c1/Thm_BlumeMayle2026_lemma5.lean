-- Prove2me | Theorems.hex_86.hex_c1.Thm_BlumeMayle2026_lemma5
-- name    : BlumeMayle2026.lemma5
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:28:43.414171+00:00
-- url     : https://prove2.me/theorems/86c15f65-1254-5825-abcd-5beeabb43e3e
-- title:
--   Lemma 5: semiprimes jump only to semiprimes
-- statement:
--   If $h>0$, $n$ and $n+h$ are squarefree composite and satisfy (1), then $n$ is a semiprime iff $n+h$ is a semiprime.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Lemma 5

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem lemma5 (n h : ℕ) (hh : 0 < h) (hn : Squarefree n) (hnc : IsComposite n)
    (hnh : Squarefree (n + h)) (hnhc : IsComposite (n + h)) (hj : Jump n h) :
    IsSqfreeSemiprime n ↔ IsSqfreeSemiprime (n + h) := by sorry

end BlumeMayle2026
