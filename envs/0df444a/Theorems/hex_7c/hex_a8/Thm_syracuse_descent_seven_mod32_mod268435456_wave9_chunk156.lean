-- Prove2me | Theorems.hex_7c.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk156
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk156
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.974546+00:00
-- url     : https://prove2.me/theorems/7ca8db95-2b47-5f66-8ec0-9d60c4beb67c
-- title:
--   Syracuse 15-step descent, wave 9 chunk 156 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 156 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_1f.Def_syracuseSevenMod32New28Step14Wave9Chunk156Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk156 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk156Classes) :
    syracuseStep^[15] n < n := by sorry
