-- Prove2me | Theorems.hex_7a.hex_ff.Thm_syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk2
-- name    : syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk2
-- status  : Proved
-- author  : @Siyuan Chen
-- created : 2026-11-23T18:35:46.852674+00:00
-- url     : https://prove2.me/theorems/7affe2f4-9f1b-4267-904a-a63e0018cef4
-- title:
--   Uniform 17-step Syracuse descent, chunk 2 of 10 modulo $2^{27}$
-- statement:
--   For every natural number $n$ whose residue modulo $2^{27}$ lies in the list `syrFifteenStep17Chunk2`, the Syracuse map descends in 17 accelerated steps: $$T^{17}(n) < n .$$ The class certificate replays 16 exact rows and a truncated terminal row inside the budget $27$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_27.hex_59.Def_syrFifteenStep17Chunk2
set_option maxRecDepth 16384

theorem syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk2 (n : ℕ)
    (h : n % 134217728 ∈ syrFifteenStep17Chunk2) :
    syracuseStep^[17] n < n := by sorry
