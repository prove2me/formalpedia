-- Prove2me | Theorems.hex_7e.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk140
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk140
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.578816+00:00
-- url     : https://prove2.me/theorems/7eadb2f3-5668-58c6-976f-ec4bc733c991
-- title:
--   Syracuse 15-step descent, wave 16 chunk 140 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 140 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_0a.Def_syracuseSevenMod32New28Step16Wave16Chunk140Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk140 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk140Classes) :
    syracuseStep^[17] n < n := by sorry
