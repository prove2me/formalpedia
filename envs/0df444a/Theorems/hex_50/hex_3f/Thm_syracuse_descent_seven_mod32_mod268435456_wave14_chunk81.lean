-- Prove2me | Theorems.hex_50.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk81
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk81
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:39.137764+00:00
-- url     : https://prove2.me/theorems/503f1271-0927-55d1-b816-e965f3eb670a
-- title:
--   Syracuse 15-step descent, wave 14 chunk 81 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 81 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ec.hex_87.Def_syracuseSevenMod32New28Step16Wave14Chunk81Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk81 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk81Classes) :
    syracuseStep^[17] n < n := by sorry
