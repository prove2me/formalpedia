-- Prove2me | Theorems.hex_a6.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk118
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk118
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.663769+00:00
-- url     : https://prove2.me/theorems/a6d58649-fde5-5922-8fc3-8d6dab4e9f72
-- title:
--   Syracuse 15-step descent, wave 15 chunk 118 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 118 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ed.hex_08.Def_syracuseSevenMod32New28Step16Wave15Chunk118Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk118 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk118Classes) :
    syracuseStep^[17] n < n := by sorry
