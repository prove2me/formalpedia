-- Prove2me | Theorems.hex_c2.hex_65.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk173
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk173
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.051159+00:00
-- url     : https://prove2.me/theorems/c265cf6c-4640-5935-ae15-b6fc798565d5
-- title:
--   Syracuse 15-step descent, wave 18 chunk 173 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 173 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_45.hex_14.Def_syracuseSevenMod32New28Step16Wave18Chunk173Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk173 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk173Classes) :
    syracuseStep^[17] n < n := by sorry
