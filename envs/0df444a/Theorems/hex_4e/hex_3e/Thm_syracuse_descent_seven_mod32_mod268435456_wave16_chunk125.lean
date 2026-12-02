-- Prove2me | Theorems.hex_4e.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk125
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk125
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.460999+00:00
-- url     : https://prove2.me/theorems/4e3ea778-6e3b-5a73-b052-95dd4bdb1bd2
-- title:
--   Syracuse 15-step descent, wave 16 chunk 125 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 125 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_94.Def_syracuseSevenMod32New28Step16Wave16Chunk125Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk125 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk125Classes) :
    syracuseStep^[17] n < n := by sorry
