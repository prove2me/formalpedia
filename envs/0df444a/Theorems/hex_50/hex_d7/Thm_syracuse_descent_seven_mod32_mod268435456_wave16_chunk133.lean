-- Prove2me | Theorems.hex_50.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk133
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk133
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.082495+00:00
-- url     : https://prove2.me/theorems/50d711db-028b-5754-8204-d1a5807cac57
-- title:
--   Syracuse 15-step descent, wave 16 chunk 133 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 133 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bb.hex_eb.Def_syracuseSevenMod32New28Step16Wave16Chunk133Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk133 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk133Classes) :
    syracuseStep^[17] n < n := by sorry
