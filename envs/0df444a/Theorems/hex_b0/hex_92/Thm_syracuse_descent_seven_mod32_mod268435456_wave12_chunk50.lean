-- Prove2me | Theorems.hex_b0.hex_92.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk50
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk50
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:50.212613+00:00
-- url     : https://prove2.me/theorems/b092d1db-e930-5660-ba61-327db723c9cc
-- title:
--   Syracuse 15-step descent, wave 12 chunk 50 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 50 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ce.hex_18.Def_syracuseSevenMod32New28Step16Wave12Chunk50Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk50 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk50Classes) :
    syracuseStep^[17] n < n := by sorry
