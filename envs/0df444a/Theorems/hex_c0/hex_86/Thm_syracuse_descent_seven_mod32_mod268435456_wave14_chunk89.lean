-- Prove2me | Theorems.hex_c0.hex_86.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk89
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk89
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.168248+00:00
-- url     : https://prove2.me/theorems/c086fa0d-e2a1-5a41-a007-0729ca4f84fd
-- title:
--   Syracuse 15-step descent, wave 14 chunk 89 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 89 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_68.Def_syracuseSevenMod32New28Step16Wave14Chunk89Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk89 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk89Classes) :
    syracuseStep^[17] n < n := by sorry
