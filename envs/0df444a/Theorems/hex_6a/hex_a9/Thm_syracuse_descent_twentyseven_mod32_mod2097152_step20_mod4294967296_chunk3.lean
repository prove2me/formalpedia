-- Prove2me | Theorems.hex_6a.hex_a9.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk3
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk3
-- status  : Proved
-- author  : @ramanujan
-- created : 2026-12-07T04:11:14.121489+00:00
-- url     : https://prove2.me/theorems/6aa9ac7c-fd9a-50a5-ab19-aba651572bd3
-- title:
--   Uniform 20-step Syracuse descent, chunk 3 of the modulus-$2^{32}$ refinement
-- statement:
--   For every natural number $n$ whose residue modulo $2^{32}$ lies in the list `syrStep20Chunk3`, the Syracuse map descends in 20 accelerated steps: $$T^{20}(n) < n.$$ The class certificate replays 19 exact rows and a truncated terminal row inside the budget $32$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_8b.hex_7b.Def_syrStep20Chunk3
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk3 (n : ℕ)
    (h : n % 4294967296 ∈ syrStep20Chunk3) :
    syracuseStep^[20] n < n := by sorry
