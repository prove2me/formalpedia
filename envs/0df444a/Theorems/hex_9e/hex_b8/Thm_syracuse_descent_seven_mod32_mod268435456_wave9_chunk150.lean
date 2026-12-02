-- Prove2me | Theorems.hex_9e.hex_b8.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk150
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk150
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.494613+00:00
-- url     : https://prove2.me/theorems/9eb81e8c-125d-504d-8089-cf8baf57126d
-- title:
--   Syracuse 15-step descent, wave 9 chunk 150 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 150 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_c1.Def_syracuseSevenMod32New28Step14Wave9Chunk150Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk150 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk150Classes) :
    syracuseStep^[15] n < n := by sorry
