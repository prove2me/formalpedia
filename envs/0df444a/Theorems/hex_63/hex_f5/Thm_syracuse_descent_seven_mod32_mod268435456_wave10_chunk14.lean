-- Prove2me | Theorems.hex_63.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk14
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk14
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:27.591121+00:00
-- url     : https://prove2.me/theorems/63f50aa6-5ab6-5257-a99f-5c56f6a06e13
-- title:
--   Syracuse 15-step descent, wave 10 chunk 14 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 14 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_4d.Def_syracuseSevenMod32New28Step16Wave10Chunk14Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk14 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk14Classes) :
    syracuseStep^[17] n < n := by sorry
