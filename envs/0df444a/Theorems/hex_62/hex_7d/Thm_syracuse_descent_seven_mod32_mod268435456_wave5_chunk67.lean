-- Prove2me | Theorems.hex_62.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk67
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk67
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:08.743381+00:00
-- url     : https://prove2.me/theorems/627d5d9b-893d-5415-a89b-c9b1f4986c0c
-- title:
--   Syracuse 15-step descent, wave 5 chunk 67 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 67 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_94.hex_66.Def_syracuseSevenMod32New28Step14Wave5Chunk67Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk67 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk67Classes) :
    syracuseStep^[15] n < n := by sorry
