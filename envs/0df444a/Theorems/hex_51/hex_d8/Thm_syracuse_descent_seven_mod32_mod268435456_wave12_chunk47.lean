-- Prove2me | Theorems.hex_51.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk47
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk47
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:49.710855+00:00
-- url     : https://prove2.me/theorems/51d8d115-bbc8-530f-b4c0-54f6dd900e61
-- title:
--   Syracuse 15-step descent, wave 12 chunk 47 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 47 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_63.hex_70.Def_syracuseSevenMod32New28Step16Wave12Chunk47Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk47 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk47Classes) :
    syracuseStep^[17] n < n := by sorry
