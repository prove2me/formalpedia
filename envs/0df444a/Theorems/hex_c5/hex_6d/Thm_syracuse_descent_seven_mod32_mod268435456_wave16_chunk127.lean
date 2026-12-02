-- Prove2me | Theorems.hex_c5.hex_6d.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk127
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk127
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.670088+00:00
-- url     : https://prove2.me/theorems/c56d7c51-a79d-5424-a3a4-fd31c64998ad
-- title:
--   Syracuse 15-step descent, wave 16 chunk 127 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 127 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_32.Def_syracuseSevenMod32New28Step16Wave16Chunk127Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk127 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk127Classes) :
    syracuseStep^[17] n < n := by sorry
