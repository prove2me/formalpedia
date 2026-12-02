-- Prove2me | Theorems.hex_a3.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk161
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk161
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.256597+00:00
-- url     : https://prove2.me/theorems/a389980d-3f9a-561c-b2ed-1bea5debf42c
-- title:
--   Syracuse 15-step descent, wave 18 chunk 161 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 161 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_94.hex_c3.Def_syracuseSevenMod32New28Step16Wave18Chunk161Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk161 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk161Classes) :
    syracuseStep^[17] n < n := by sorry
