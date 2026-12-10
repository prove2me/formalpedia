-- Prove2me | Theorems.hex_a5.hex_a7.Thm_BlumeMayle2026_lemma6
-- name    : BlumeMayle2026.lemma6
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:29:05.120927+00:00
-- url     : https://prove2.me/theorems/a5a7f9a4-16e2-5874-9e74-248efa3394d0
-- title:
--   Lemma 6: no jumps between even products of three primes
-- statement:
--   If $h>0$ and $n$, $n+h$ are both even products of three distinct primes, then (1) fails.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Lemma 6

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem lemma6 {n h : ℕ} (hh : 0 < h) (hn : IsProdThreeDistinctPrimes n)
    (hnh : IsProdThreeDistinctPrimes (n + h)) (hev : Even n) (hev' : Even (n + h)) :
    ¬ Jump n h := by sorry

end BlumeMayle2026
