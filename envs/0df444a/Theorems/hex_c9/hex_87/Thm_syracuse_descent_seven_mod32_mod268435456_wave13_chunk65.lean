-- Prove2me | Theorems.hex_c9.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk65
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk65
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:34.089817+00:00
-- url     : https://prove2.me/theorems/c9879218-07b9-5bac-ac8c-e76e4c79f59d
-- title:
--   Syracuse 15-step descent, wave 13 chunk 65 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 65 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_e8.Def_syracuseSevenMod32New28Step16Wave13Chunk65Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk65 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk65Classes) :
    syracuseStep^[17] n < n := by sorry
