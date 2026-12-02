-- Prove2me | Theorems.hex_b7.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk44
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk44
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:14.994674+00:00
-- url     : https://prove2.me/theorems/b7e2361f-e5e9-5dc5-b10c-26060a4bf4b2
-- title:
--   Syracuse 15-step descent, wave 4 chunk 44 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 44 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_a3.Def_syracuseSevenMod32New28Step14Wave4Chunk44Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk44 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk44Classes) :
    syracuseStep^[15] n < n := by sorry
