-- Prove2me | Theorems.hex_50.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk158
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk158
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:56.133751+00:00
-- url     : https://prove2.me/theorems/50994ae5-264c-57a8-be15-7f410f40facb
-- title:
--   Syracuse 15-step descent, wave 17 chunk 158 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 158 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e4.hex_ab.Def_syracuseSevenMod32New28Step16Wave17Chunk158Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk158 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk158Classes) :
    syracuseStep^[17] n < n := by sorry
