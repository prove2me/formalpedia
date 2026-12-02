-- Prove2me | Theorems.hex_8e.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk07
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk07
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.252725+00:00
-- url     : https://prove2.me/theorems/8ee240b0-53c5-5bf4-8f53-8d2f4832e8fb
-- title:
--   Syracuse 15-step descent, wave 10 chunk 7 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 7 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_a7.Def_syracuseSevenMod32New28Step16Wave10Chunk07Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk07 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk07Classes) :
    syracuseStep^[17] n < n := by sorry
