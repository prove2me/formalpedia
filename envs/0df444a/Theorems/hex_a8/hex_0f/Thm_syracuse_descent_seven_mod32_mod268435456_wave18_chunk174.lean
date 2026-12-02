-- Prove2me | Theorems.hex_a8.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk174
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk174
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:14.037593+00:00
-- url     : https://prove2.me/theorems/a80f9d18-5d05-40da-8366-41a77bd2d640
-- title:
--   Syracuse 15-step descent, wave 18 chunk 174 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 174 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_75.hex_ae.Def_syracuseSevenMod32New28Step16Wave18Chunk174Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk174 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk174Classes) :
    syracuseStep^[17] n < n := by sorry
