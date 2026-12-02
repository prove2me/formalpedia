-- Prove2me | Theorems.hex_b3.hex_72.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk45
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk45
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:48.838299+00:00
-- url     : https://prove2.me/theorems/b3723e1e-35aa-5d0b-9792-2ca82fe8ebe4
-- title:
--   Syracuse 15-step descent, wave 12 chunk 45 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 45 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_be.hex_d3.Def_syracuseSevenMod32New28Step16Wave12Chunk45Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk45 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk45Classes) :
    syracuseStep^[17] n < n := by sorry
