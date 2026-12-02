-- Prove2me | Theorems.hex_9f.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk91
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk91
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.471645+00:00
-- url     : https://prove2.me/theorems/9fc6a8c3-8865-5dc6-aa4c-65b695a03cf2
-- title:
--   Syracuse 15-step descent, wave 14 chunk 91 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 91 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fa.hex_a1.Def_syracuseSevenMod32New28Step16Wave14Chunk91Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk91 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk91Classes) :
    syracuseStep^[17] n < n := by sorry
