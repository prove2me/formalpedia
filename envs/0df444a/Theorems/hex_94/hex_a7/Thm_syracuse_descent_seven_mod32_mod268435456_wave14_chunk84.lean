-- Prove2me | Theorems.hex_94.hex_a7.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk84
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk84
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:39.719579+00:00
-- url     : https://prove2.me/theorems/94a7de27-1d34-56f4-b209-0c8a469bbc8b
-- title:
--   Syracuse 15-step descent, wave 14 chunk 84 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 84 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_29.Def_syracuseSevenMod32New28Step16Wave14Chunk84Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk84 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk84Classes) :
    syracuseStep^[17] n < n := by sorry
