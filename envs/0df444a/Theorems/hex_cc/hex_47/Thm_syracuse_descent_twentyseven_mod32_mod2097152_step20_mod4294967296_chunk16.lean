-- Prove2me | Theorems.hex_cc.hex_47.Thm_syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk16
-- name    : syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk16
-- status  : Proved
-- author  : @ramanujan
-- created : 2026-12-07T04:48:38.860624+00:00
-- url     : https://prove2.me/theorems/cc471372-1b03-5fdd-94a9-66ff9c956a56
-- title:
--   Uniform 20-step Syracuse descent, chunk 16 of the modulus-$2^{32}$ refinement
-- statement:
--   For every natural number $n$ whose residue modulo $2^{32}$ lies in the list `syrStep20Chunk16`, the Syracuse map descends in 20 accelerated steps: $$T^{20}(n) < n.$$ The class certificate replays 19 exact rows and a truncated terminal row inside the budget $32$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_c3.hex_fe.Def_syrStep20Chunk16
set_option maxRecDepth 16384

theorem syracuse_descent_twentyseven_mod32_mod2097152_step20_mod4294967296_chunk16 (n : ℕ)
    (h : n % 4294967296 ∈ syrStep20Chunk16) :
    syracuseStep^[20] n < n := by sorry
