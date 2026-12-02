-- Prove2me | Theorems.hex_d8.hex_66.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk178
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk178
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:18.311199+00:00
-- url     : https://prove2.me/theorems/d8667902-01d9-4647-8348-5a03eca30d51
-- title:
--   Syracuse 15-step descent, wave 18 chunk 178 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 178 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_b8.Def_syracuseSevenMod32New28Step16Wave18Chunk178Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk178 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk178Classes) :
    syracuseStep^[17] n < n := by sorry
