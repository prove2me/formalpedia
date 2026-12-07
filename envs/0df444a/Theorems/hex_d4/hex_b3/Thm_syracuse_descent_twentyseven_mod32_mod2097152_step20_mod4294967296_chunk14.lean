-- Prove2me | Theorems.hex_d4.hex_b3.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk14
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk14
-- status  : Proved
-- author  : @ramanujan
-- created : 2026-12-07T04:45:18.250681+00:00
-- url     : https://prove2.me/theorems/d4b33324-9c34-5e25-a335-f6b113a44650
-- title:
--   Uniform 20-step Syracuse descent, chunk 14 of the modulus-$2^{32}$ refinement
-- statement:
--   For every natural number $n$ whose residue modulo $2^{32}$ lies in the list `syrStep20Chunk14`, the Syracuse map descends in 20 accelerated steps: $$T^{20}(n) < n.$$ The class certificate replays 19 exact rows and a truncated terminal row inside the budget $32$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_98.hex_9d.Def_syrStep20Chunk14
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk14 (n : ℕ)
    (h : n % 4294967296 ∈ syrStep20Chunk14) :
    syracuseStep^[20] n < n := by sorry
