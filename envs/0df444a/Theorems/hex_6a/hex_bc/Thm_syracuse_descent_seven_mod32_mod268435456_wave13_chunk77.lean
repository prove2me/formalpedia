-- Prove2me | Theorems.hex_6a.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk77
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk77
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.184694+00:00
-- url     : https://prove2.me/theorems/6abc9d96-4460-578c-8585-275f12a459d3
-- title:
--   Syracuse 15-step descent, wave 13 chunk 77 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 77 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_a2.Def_syracuseSevenMod32New28Step16Wave13Chunk77Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk77 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk77Classes) :
    syracuseStep^[17] n < n := by sorry
