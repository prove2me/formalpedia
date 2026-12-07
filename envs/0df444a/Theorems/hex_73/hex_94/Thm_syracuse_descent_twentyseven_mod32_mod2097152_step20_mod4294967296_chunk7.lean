-- Prove2me | Theorems.hex_73.hex_94.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk7
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk7
-- status  : Proved
-- author  : @ramanujan
-- created : 2026-12-07T04:18:21.325455+00:00
-- url     : https://prove2.me/theorems/739402ba-c805-518c-a0c2-43db2fa1ff0c
-- title:
--   Uniform 20-step Syracuse descent, chunk 7 of the modulus-$2^{32}$ refinement
-- statement:
--   For every natural number $n$ whose residue modulo $2^{32}$ lies in the list `syrStep20Chunk7`, the Syracuse map descends in 20 accelerated steps: $$T^{20}(n) < n.$$ The class certificate replays 19 exact rows and a truncated terminal row inside the budget $32$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_81.hex_0c.Def_syrStep20Chunk7
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk7 (n : ℕ)
    (h : n % 4294967296 ∈ syrStep20Chunk7) :
    syracuseStep^[20] n < n := by sorry
