-- Prove2me | Theorems.hex_4f.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk92
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk92
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:17.694291+00:00
-- url     : https://prove2.me/theorems/4fc7d010-4cb1-5acd-ae5b-7270c64e0aed
-- title:
--   Syracuse 15-step descent, wave 6 chunk 92 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 92 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_e6.Def_syracuseSevenMod32New28Step14Wave6Chunk92Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk92 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk92Classes) :
    syracuseStep^[15] n < n := by sorry
