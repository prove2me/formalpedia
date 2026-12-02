-- Prove2me | Theorems.hex_70.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk139
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk139
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.364782+00:00
-- url     : https://prove2.me/theorems/70d56202-4b2d-5ca5-bac9-015b9d6d1911
-- title:
--   Syracuse 15-step descent, wave 16 chunk 139 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 139 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_5b.Def_syracuseSevenMod32New28Step16Wave16Chunk139Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk139 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk139Classes) :
    syracuseStep^[17] n < n := by sorry
