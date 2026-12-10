-- Prove2me | Theorems.hex_90.hex_4b.Thm_BlumeMayle2026_corollary2
-- name    : BlumeMayle2026.corollary2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:27:57.524503+00:00
-- url     : https://prove2.me/theorems/904bdb2f-e8ec-58f4-9c02-d553e341e3c0
-- title:
--   Corollary 2: the case $h=12$
-- statement:
--   Let $n$ be composite with $n$ and $n+12$ squarefree. Then (1) holds for $h=12$ iff $n=p(p+8)$ with $p,p+2,p+6,p+8$ all prime.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), Corollary 2

import Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
import Mathlib

namespace BlumeMayle2026

theorem corollary2 (n : ℕ) (hnc : IsComposite n) (hn : Squarefree n) (hnh : Squarefree (n + 12)) :
    Jump n 12 ↔ ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ (p + 6).Prime ∧ (p + 8).Prime ∧
      n = p * (p + 8) := by sorry

end BlumeMayle2026
