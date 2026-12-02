-- Prove2me | Theorems.hex_65.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk117
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk117
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.557988+00:00
-- url     : https://prove2.me/theorems/657434f8-8d3b-5db1-8e14-247ecbe43e6f
-- title:
--   Syracuse 15-step descent, wave 15 chunk 117 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 117 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_57.Def_syracuseSevenMod32New28Step16Wave15Chunk117Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk117 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk117Classes) :
    syracuseStep^[17] n < n := by sorry
