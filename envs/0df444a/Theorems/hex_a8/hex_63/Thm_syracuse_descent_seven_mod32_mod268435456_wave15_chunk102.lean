-- Prove2me | Theorems.hex_a8.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk102
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk102
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.071393+00:00
-- url     : https://prove2.me/theorems/a8630d7d-c6e4-5298-864c-857befc04b23
-- title:
--   Syracuse 15-step descent, wave 15 chunk 102 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 102 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_b1.Def_syracuseSevenMod32New28Step16Wave15Chunk102Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk102 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk102Classes) :
    syracuseStep^[17] n < n := by sorry
