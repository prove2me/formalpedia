-- Prove2me | Theorems.hex_b2.hex_97.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk179
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk179
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.779191+00:00
-- url     : https://prove2.me/theorems/b2972f1a-f165-5325-8e4d-22c9ae3b8e14
-- title:
--   Syracuse 15-step descent, wave 18 chunk 179 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 179 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_25.Def_syracuseSevenMod32New28Step16Wave18Chunk179Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk179 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk179Classes) :
    syracuseStep^[17] n < n := by sorry
