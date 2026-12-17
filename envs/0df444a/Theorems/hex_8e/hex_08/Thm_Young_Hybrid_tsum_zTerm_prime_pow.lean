-- Prove2me | Theorems.hex_8e.hex_08.Thm_Young_Hybrid_tsum_zTerm_prime_pow
-- name    : Young.Hybrid.tsum_zTerm_prime_pow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:45.566628+00:00
-- url     : https://prove2.me/theorems/8e082bae-95af-5e4b-b104-cfee2f3111a3
-- title:
--   The Euler factor of Z_{c,d} at p
-- statement:
--   The Euler factor of $Z_{c,d}$ at $p$: $1 + g(p) x/(1 - x)$ with $x = p^{-s}$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L289-L303

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.tsum_zTerm_prime_pow {c d p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ∑' e, zTerm c d s (p ^ e) =
      1 + zLoc c d p * ((p : ℂ) ^ (-s) / (1 - (p : ℂ) ^ (-s))) := by sorry
