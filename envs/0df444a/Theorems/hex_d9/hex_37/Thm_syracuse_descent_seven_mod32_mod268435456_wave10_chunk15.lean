-- Prove2me | Theorems.hex_d9.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk15
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk15
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:27.531035+00:00
-- url     : https://prove2.me/theorems/d93769d3-257d-55a0-b852-cf2a4707834b
-- title:
--   Syracuse 15-step descent, wave 10 chunk 15 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 15 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_25.Def_syracuseSevenMod32New28Step16Wave10Chunk15Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk15 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk15Classes) :
    syracuseStep^[17] n < n := by sorry
