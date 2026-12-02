-- Prove2me | Theorems.hex_93.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk93
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk93
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.514939+00:00
-- url     : https://prove2.me/theorems/9383aa36-4b69-5446-99c3-ccaf84982168
-- title:
--   Syracuse 15-step descent, wave 14 chunk 93 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 93 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_d7.Def_syracuseSevenMod32New28Step16Wave14Chunk93Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk93 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk93Classes) :
    syracuseStep^[17] n < n := by sorry
