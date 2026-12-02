-- Prove2me | Theorems.hex_d6.hex_16.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk126
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk126
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.005894+00:00
-- url     : https://prove2.me/theorems/d616d60a-a02e-5da5-af9b-57c74b5becd4
-- title:
--   Syracuse 15-step descent, wave 16 chunk 126 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 126 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6c.hex_fc.Def_syracuseSevenMod32New28Step16Wave16Chunk126Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk126 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk126Classes) :
    syracuseStep^[17] n < n := by sorry
