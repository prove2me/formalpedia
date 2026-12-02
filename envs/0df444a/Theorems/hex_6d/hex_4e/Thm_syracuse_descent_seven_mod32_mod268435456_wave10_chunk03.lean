-- Prove2me | Theorems.hex_6d.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk03
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk03
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.33083+00:00
-- url     : https://prove2.me/theorems/6d4e3ff9-de52-539a-b9c2-35a9be5e87c7
-- title:
--   Syracuse 15-step descent, wave 10 chunk 3 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 3 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_ac.Def_syracuseSevenMod32New28Step16Wave10Chunk03Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk03 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk03Classes) :
    syracuseStep^[17] n < n := by sorry
