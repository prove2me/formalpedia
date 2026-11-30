-- Prove2me | Theorems.hex_50.hex_38.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step19_mod2147483648_chunk4
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step19_mod2147483648_chunk4
-- status  : Proved
-- author  : @Siyuan Chen
-- created : 2026-11-23T17:59:48.099399+00:00
-- url     : https://prove2.me/theorems/50388258-9721-432e-9c37-5a5ba594a967
-- title:
--   Uniform 19-step Syracuse descent, chunk 4 of 10 modulo $2^{31}$
-- statement:
--   For every natural number $n$ whose residue modulo $2^{31}$ lies in the list `syrStep19Chunk4`, the Syracuse map descends in 19 accelerated steps: $$T^{19}(n) < n .$$ The class certificate replays 18 exact rows and a truncated terminal row inside the budget $31$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_6d.hex_67.Def_syrStep19Chunk4
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step19_mod2147483648_chunk4 (n : ℕ)
    (h : n % 2147483648 ∈ syrStep19Chunk4) :
    syracuseStep^[19] n < n := by sorry
