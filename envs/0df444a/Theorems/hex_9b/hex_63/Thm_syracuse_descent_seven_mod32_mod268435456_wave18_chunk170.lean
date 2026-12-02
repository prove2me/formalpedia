-- Prove2me | Theorems.hex_9b.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk170
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk170
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.008966+00:00
-- url     : https://prove2.me/theorems/9b63d48d-2395-58a7-bd7f-5e4d1441a2b9
-- title:
--   Syracuse 15-step descent, wave 18 chunk 170 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 170 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_65.Def_syracuseSevenMod32New28Step16Wave18Chunk170Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk170 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk170Classes) :
    syracuseStep^[17] n < n := by sorry
