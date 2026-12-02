-- Prove2me | Theorems.hex_61.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk96
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk96
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:41.018322+00:00
-- url     : https://prove2.me/theorems/61405d64-d7a2-544d-acea-7d41a18d5929
-- title:
--   Syracuse 15-step descent, wave 14 chunk 96 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 96 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_77.Def_syracuseSevenMod32New28Step16Wave14Chunk96Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk96 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk96Classes) :
    syracuseStep^[17] n < n := by sorry
