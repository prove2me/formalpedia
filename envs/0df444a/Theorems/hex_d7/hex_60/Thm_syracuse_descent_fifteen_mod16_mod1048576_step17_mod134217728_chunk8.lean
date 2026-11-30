-- Prove2me | Theorems.hex_d7.hex_60.Thm_syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk8
-- name    : syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk8
-- status  : Proved
-- author  : @Siyuan Chen
-- created : 2026-11-23T18:35:54.698296+00:00
-- url     : https://prove2.me/theorems/d760d7ce-a774-416c-b0eb-407aa0008d1e
-- title:
--   Uniform 17-step Syracuse descent, chunk 8 of 10 modulo $2^{27}$
-- statement:
--   For every natural number $n$ whose residue modulo $2^{27}$ lies in the list `syrFifteenStep17Chunk8`, the Syracuse map descends in 17 accelerated steps: $$T^{17}(n) < n .$$ The class certificate replays 16 exact rows and a truncated terminal row inside the budget $27$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_bf.hex_7a.Def_syrFifteenStep17Chunk8
set_option maxRecDepth 16384

theorem syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk8 (n : ℕ)
    (h : n % 134217728 ∈ syrFifteenStep17Chunk8) :
    syracuseStep^[17] n < n := by sorry
