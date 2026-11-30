-- Prove2me | Theorems.hex_77.hex_c5.Thm_syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk7
-- name    : syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk7
-- status  : Proved
-- author  : @Siyuan Chen
-- created : 2026-11-23T18:36:00.80032+00:00
-- url     : https://prove2.me/theorems/77c5df80-3d71-4366-8089-ac78e48b1dda
-- title:
--   Uniform 17-step Syracuse descent, chunk 7 of 10 modulo $2^{27}$
-- statement:
--   For every natural number $n$ whose residue modulo $2^{27}$ lies in the list `syrFifteenStep17Chunk7`, the Syracuse map descends in 17 accelerated steps: $$T^{17}(n) < n .$$ The class certificate replays 16 exact rows and a truncated terminal row inside the budget $27$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_ce.hex_5b.Def_syrFifteenStep17Chunk7
set_option maxRecDepth 16384

theorem syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk7 (n : ℕ)
    (h : n % 134217728 ∈ syrFifteenStep17Chunk7) :
    syracuseStep^[17] n < n := by sorry
