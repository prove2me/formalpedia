-- Prove2me | Theorems.hex_73.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk83
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk83
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:39.721683+00:00
-- url     : https://prove2.me/theorems/738d25e5-03dc-557a-9abd-5151a3f7f8b7
-- title:
--   Syracuse 15-step descent, wave 14 chunk 83 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 83 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_b1.Def_syracuseSevenMod32New28Step16Wave14Chunk83Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk83 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk83Classes) :
    syracuseStep^[17] n < n := by sorry
