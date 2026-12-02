-- Prove2me | Theorems.hex_c9.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk131
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk131
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.95316+00:00
-- url     : https://prove2.me/theorems/c969d56e-239a-51f3-9fa2-810524c04445
-- title:
--   Syracuse 15-step descent, wave 16 chunk 131 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 131 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_d1.Def_syracuseSevenMod32New28Step16Wave16Chunk131Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk131 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk131Classes) :
    syracuseStep^[17] n < n := by sorry
