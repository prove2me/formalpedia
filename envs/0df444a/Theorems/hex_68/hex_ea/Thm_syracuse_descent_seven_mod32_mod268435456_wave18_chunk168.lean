-- Prove2me | Theorems.hex_68.hex_ea.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk168
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk168
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.120384+00:00
-- url     : https://prove2.me/theorems/68ea88db-4eb3-5078-b92f-4043a4ff2838
-- title:
--   Syracuse 15-step descent, wave 18 chunk 168 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 168 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_15.Def_syracuseSevenMod32New28Step16Wave18Chunk168Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk168 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk168Classes) :
    syracuseStep^[17] n < n := by sorry
