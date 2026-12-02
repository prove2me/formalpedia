-- Prove2me | Theorems.hex_75.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk87
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk87
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:39.856337+00:00
-- url     : https://prove2.me/theorems/75a5ce96-e8fa-5db5-8879-da5751c524d7
-- title:
--   Syracuse 15-step descent, wave 14 chunk 87 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 87 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_11.Def_syracuseSevenMod32New28Step16Wave14Chunk87Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk87 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk87Classes) :
    syracuseStep^[17] n < n := by sorry
