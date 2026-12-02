-- Prove2me | Theorems.hex_91.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk101
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk101
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:27.976988+00:00
-- url     : https://prove2.me/theorems/918bf007-2c5c-51c3-b06d-3a602ee55f4e
-- title:
--   Syracuse 15-step descent, wave 15 chunk 101 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 101 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_24.Def_syracuseSevenMod32New28Step16Wave15Chunk101Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk101 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk101Classes) :
    syracuseStep^[17] n < n := by sorry
