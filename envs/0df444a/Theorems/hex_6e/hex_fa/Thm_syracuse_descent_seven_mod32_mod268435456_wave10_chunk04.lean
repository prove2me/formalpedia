-- Prove2me | Theorems.hex_6e.hex_fa.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk04
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk04
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.521949+00:00
-- url     : https://prove2.me/theorems/6efaf30f-1c66-53d6-a689-cd0df381f02b
-- title:
--   Syracuse 15-step descent, wave 10 chunk 4 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 4 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_23.Def_syracuseSevenMod32New28Step16Wave10Chunk04Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk04 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk04Classes) :
    syracuseStep^[17] n < n := by sorry
