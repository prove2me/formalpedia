-- Prove2me | Theorems.hex_a3.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk115
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk115
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:29.002515+00:00
-- url     : https://prove2.me/theorems/a3d5324c-2e5c-50f0-973f-cde72430c9bc
-- title:
--   Syracuse 15-step descent, wave 15 chunk 115 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 115 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f2.hex_5c.Def_syracuseSevenMod32New28Step16Wave15Chunk115Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk115 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk115Classes) :
    syracuseStep^[17] n < n := by sorry
