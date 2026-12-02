-- Prove2me | Theorems.hex_a0.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk148
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk148
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.414366+00:00
-- url     : https://prove2.me/theorems/a0f8b212-d23d-51c1-bd7a-bdb5d5d64e43
-- title:
--   Syracuse 15-step descent, wave 17 chunk 148 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 148 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_95.Def_syracuseSevenMod32New28Step16Wave17Chunk148Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk148 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk148Classes) :
    syracuseStep^[17] n < n := by sorry
