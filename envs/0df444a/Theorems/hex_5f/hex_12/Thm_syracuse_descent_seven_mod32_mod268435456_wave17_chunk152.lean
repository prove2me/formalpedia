-- Prove2me | Theorems.hex_5f.hex_12.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk152
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk152
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.711351+00:00
-- url     : https://prove2.me/theorems/5f12882a-865e-58fc-81b9-0ad0e29b9fd2
-- title:
--   Syracuse 15-step descent, wave 17 chunk 152 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 152 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_a4.Def_syracuseSevenMod32New28Step16Wave17Chunk152Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk152 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk152Classes) :
    syracuseStep^[17] n < n := by sorry
