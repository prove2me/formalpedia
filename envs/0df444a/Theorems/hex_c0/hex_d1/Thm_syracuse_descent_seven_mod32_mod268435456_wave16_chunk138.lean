-- Prove2me | Theorems.hex_c0.hex_d1.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk138
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk138
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.85333+00:00
-- url     : https://prove2.me/theorems/c0d175c9-a8d7-581b-b32a-e5b81d9f3d41
-- title:
--   Syracuse 15-step descent, wave 16 chunk 138 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 138 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_92.Def_syracuseSevenMod32New28Step16Wave16Chunk138Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk138 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk138Classes) :
    syracuseStep^[17] n < n := by sorry
