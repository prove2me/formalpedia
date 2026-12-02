-- Prove2me | Theorems.hex_4c.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk41
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk41
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:14.769912+00:00
-- url     : https://prove2.me/theorems/4c1ee303-f526-55cc-aff2-2455594643b7
-- title:
--   Syracuse 15-step descent, wave 4 chunk 41 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 41 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_8e.Def_syracuseSevenMod32New28Step14Wave4Chunk41Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk41 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk41Classes) :
    syracuseStep^[15] n < n := by sorry
