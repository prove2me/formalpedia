-- Prove2me | Theorems.hex_a4.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk153
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk153
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.315273+00:00
-- url     : https://prove2.me/theorems/a4429ce0-37ec-50a5-9b5a-0b20bc98999f
-- title:
--   Syracuse 15-step descent, wave 17 chunk 153 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 153 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_7a.Def_syracuseSevenMod32New28Step16Wave17Chunk153Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk153 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk153Classes) :
    syracuseStep^[17] n < n := by sorry
