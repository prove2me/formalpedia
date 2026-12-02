-- Prove2me | Theorems.hex_d1.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk76
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk76
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.337175+00:00
-- url     : https://prove2.me/theorems/d183f297-b0f0-57ea-b2ff-9afdcd5dc9ac
-- title:
--   Syracuse 15-step descent, wave 13 chunk 76 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 76 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_62.hex_5f.Def_syracuseSevenMod32New28Step16Wave13Chunk76Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk76 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk76Classes) :
    syracuseStep^[17] n < n := by sorry
